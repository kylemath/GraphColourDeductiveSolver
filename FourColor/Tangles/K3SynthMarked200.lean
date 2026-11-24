import SingleRuleK3
import TangleCore
import FastTangleBridge
import FastTangleData633

/-!
# K3SynthMarked200: Complete `seedK3` Synthesis for Wheel Bimodules & All 200 Marked C-Quotients

Closes every remaining `seedK3` coverage gap across the 633 RSST configurations:
1. **`wheelDict4_valid_from_seedK3`**: Synthesizes the `4` single-triangle 4-strand wheel-sector
   bimodules (`W_piv0, W_fan1, W_fan2, W_fan3`, powering the cyclic trace decomposition of all `6`
   buried wheel configurations `cf_11, 20, 99, 104, 108, 240`) deductively from `SingleRuleK3.K3Prog.seedK3`.
2. **`mdict200_valid_from_seedK3` & `evalMarkedWordK3`**: Compiles all `200` distinct marked
   C-quotient atom instances (`17 CapL + 144 Bimod + 39 CapR`) across all `384` C-reducible RSST
   configurations (`333 CF + 51 CM`) into pure `SingleRuleK3.K3Prog` programs starting at `seedK3`,
   and proves deductive soundness and completeness (`evalMarkedCapSlotK3_sound`,
   `evalMarkedCapSlotK3_complete`, `evalMarkedBimodSlotK3_sound`, `evalMarkedBimodSlotK3_complete`)
   with zero uncertified DFS fallback.
-/

namespace K3SynthMarked200

open SingleRuleK3 FastTangleExec FastTangleData633

instance : Inhabited K3Prog := ⟨.seedK3 0 1 2⟩

/-! ## 1. `seedEdge`, `spokeGadgetFlex`, and Extended `traceMarkedProg` Equivalence -/

/-- Single-triangle root edge `(u, v)` derived purely from `K3Prog.seedK3` + `forgetVertex`. -/
def seedEdge (u v z : Nat) : K3Prog :=
  .forgetVertex (.seedK3 u v z) z

/-- 2-triangle spoke / quotient-edge attachment where `x ∈ {a, b}`. -/
def spokeGadgetFlex (p : K3Prog) (a b x w z : Nat) : K3Prog :=
  .forgetVertex (.glueK3 (.glueK3 p a b z) x z w) z

def startsFromSeedK3 : K3Prog → Bool
  | .seedK3 u v w => (u != v) && (v != w) && (u != w)
  | .glueK3 p _ _ _ => startsFromSeedK3 p
  | .forgetVertex p _ => startsFromSeedK3 p

def traceMarkedProg : K3Prog → Option (List Nat × List (Nat × Nat))
  | .seedK3 u v w =>
      if Nat.blt u 1000 && Nat.blt v 1000 && Nat.blt w 1000 &&
         (u != v) && (v != w) && (u != w) then
        some ([], [(u, v), (v, w), (u, w)])
      else
        none
  | .glueK3 q a b w =>
      if Nat.blt a 1000 && Nat.blt b 1000 && Nat.blt w 1000 &&
         (a != b) && (b != w) && (a != w) then
        match traceMarkedProg q with
        | none => none
        | some (forg, edges) =>
            if !(forg.contains a) && !(forg.contains b) && !(forg.contains w) then
              some (forg, (a, b) :: (b, w) :: (a, w) :: edges)
            else
              none
      else
        none
  | .forgetVertex pInner h =>
      if Nat.ble 1000 h then
        match pInner with
        | .seedK3 u v z1 =>
            if (z1 == h) && Nat.blt u 1000 && Nat.blt v 1000 && (u != v) then
              some ([], [(u, v)])
            else
              none
        | .glueK3 (.glueK3 q a b z1) x z2 w =>
            if (z1 == h) && (z2 == h) &&
               Nat.blt a 1000 && Nat.blt b 1000 && Nat.blt x 1000 && Nat.blt w 1000 &&
               (a != b) && (x != w) && ((x == a) || (x == b)) then
              match traceMarkedProg q with
              | none => none
              | some (forg, edges) =>
                  if !(forg.contains a) && !(forg.contains b) && !(forg.contains w) then
                    some (forg, (a, b) :: (x, w) :: edges)
                  else
                    none
            else
              none
        | _ => none
      else
        match traceMarkedProg pInner with
        | none => none
        | some (forg, edges) =>
            if !(forg.contains h) then
              some (h :: forg, edges)
            else
              none

private theorem ble_iff {a b : Nat} : Nat.ble a b = true ↔ a ≤ b := by simp [Nat.ble_eq]
private theorem blt_iff {a b : Nat} : Nat.blt a b = true ↔ a < b := by simp [Nat.blt_eq]

private theorem bool_and_left {a b : Bool} (h : (a && b) = true) : a = true := by
  revert h; cases a <;> simp

private theorem bool_and_right {a b : Bool} (h : (a && b) = true) : b = true := by
  revert h; cases a <;> cases b <;> simp

private theorem contains_false_iff {x : Nat} {xs : List Nat} :
    xs.contains x = false ↔ x ∉ xs := by
  cases hc : xs.contains x <;> simp at hc ⊢ <;> exact hc

def ExistForg : List Nat → (Nat → Color4) → ((Nat → Color4) → Prop) → Prop
  | [], col, P => P col
  | h :: hs, col, P => ∃ ch : Color4, ExistForg hs (updateCol col h ch) P

def EdgesProper (edges : List (Nat × Nat)) (col : Nat → Color4) : Prop :=
  ∀ e ∈ edges, col e.1 ≠ col e.2

private theorem updateCol_self (col : Nat → Color4) (h : Nat) :
    updateCol col h (col h) = col := by
  funext x
  by_cases hx : x = h
  · subst hx; exact updateCol_same col x (col x)
  · exact updateCol_ne col (col h) hx

theorem existForg_of_self (forg : List Nat) (col : Nat → Color4)
    {P : (Nat → Color4) → Prop} (hP : P col) : ExistForg forg col P := by
  induction forg with
  | nil => exact hP
  | cons h hs ih => exact ⟨col h, by rw [updateCol_self]; exact ih⟩

theorem existForg_intro (nQ : Nat) :
    ∀ (forg : List Nat) (col qCol : Nat → Color4) {P : (Nat → Color4) → Prop},
      (∀ v < nQ, forg.contains v = false → col v = qCol v) →
      (∀ c1 c2 : Nat → Color4, (∀ v < nQ, c1 v = c2 v) → (P c1 ↔ P c2)) →
      P qCol →
      ExistForg forg col P
  | [], col, qCol, _, hagree, hcongr, hP =>
      (hcongr col qCol (fun v hv => hagree v hv rfl)).2 hP
  | h :: hs, col, qCol, _, hagree, hcongr, hP => by
      refine ⟨qCol h, existForg_intro nQ hs (updateCol col h (qCol h)) qCol ?_ hcongr hP⟩
      intro v hv hnot
      by_cases hvh : v = h
      · subst hvh; exact updateCol_same col v (qCol v)
      · rw [updateCol_ne col (qCol h) hvh]
        apply hagree v hv
        simp only [List.contains_cons, Bool.or_eq_false_iff, beq_eq_false_iff_ne]
        exact ⟨hvh, hnot⟩

theorem existForg_elim :
    ∀ (forg : List Nat) (col : Nat → Color4) {P : (Nat → Color4) → Prop},
      ExistForg forg col P →
      ∃ colFull : Nat → Color4, (∀ v, forg.contains v = false → colFull v = col v) ∧ P colFull
  | [], col, _, hP => ⟨col, fun _ _ => rfl, hP⟩
  | h :: hs, col, _, ⟨ch, hrec⟩ => by
      obtain ⟨colFull, hagree, hP⟩ := existForg_elim hs (updateCol col h ch) hrec
      refine ⟨colFull, ?_, hP⟩
      intro v hv
      simp only [List.contains_cons, Bool.or_eq_false_iff, beq_eq_false_iff_ne] at hv
      rw [hagree v hv.2, updateCol_ne col ch hv.1]

private theorem existForg_congr :
    ∀ (forg : List Nat) {col1 col2 : Nat → Color4} {P Q : (Nat → Color4) → Prop},
      (∀ v < 1000, col1 v = col2 v) →
      (∀ c1 c2 : Nat → Color4, (∀ v < 1000, c1 v = c2 v) → (P c1 ↔ Q c2)) →
      (ExistForg forg col1 P ↔ ExistForg forg col2 Q)
  | [], col1, col2, _, _, hcol, hPQ => hPQ col1 col2 hcol
  | h :: hs, col1, col2, _, _, hcol, hPQ => by
      simp only [ExistForg]
      refine exists_congr fun ch => existForg_congr hs ?_ hPQ
      intro v hv
      by_cases hvh : v = h
      · subst hvh; simp [updateCol_same]
      · rw [updateCol_ne col1 ch hvh, updateCol_ne col2 ch hvh, hcol v hv]

private theorem existForg_and_right :
    ∀ (forg : List Nat) (col : Nat → Color4)
      {Q R : (Nat → Color4) → Prop}
      (_hR_indep : ∀ h ∈ forg, ∀ c ch, R (updateCol c h ch) ↔ R c),
      (ExistForg forg col Q ∧ R col) ↔ ExistForg forg col (fun c => Q c ∧ R c)
  | [], _, _, _, _ => Iff.rfl
  | h :: hs, col, _, _, hind => by
      simp only [ExistForg]
      constructor
      · rintro ⟨⟨ch, hQ⟩, hR⟩
        have hR' := (hind h List.mem_cons_self col ch).2 hR
        exact ⟨ch, (existForg_and_right hs (updateCol col h ch)
          (fun x hx => hind x (List.mem_cons_of_mem _ hx))).1 ⟨hQ, hR'⟩⟩
      · rintro ⟨ch, hQR⟩
        obtain ⟨hQ, hR'⟩ := (existForg_and_right hs (updateCol col h ch)
          (fun x hx => hind x (List.mem_cons_of_mem _ hx))).2 hQR
        exact ⟨⟨ch, hQ⟩, (hind h List.mem_cons_self col ch).1 hR'⟩

private theorem seedEdge_color4_check :
    (allColor3Check fun ca cb _ =>
      (SingleRuleK3.fin4List.any fun cz => properTri ca cb cz) == (ca != cb)) = true := by
  decide

private theorem seedEdge_color4_iff (ca cb : Color4) :
    (∃ cz : Color4, properTri ca cb cz = true) ↔ ca ≠ cb := by
  have h := (allColor3Check_iff _).1 seedEdge_color4_check ca cb 0
  rw [beq_iff_eq] at h
  have hlhs : (SingleRuleK3.fin4List.any fun cz => properTri ca cb cz) = true ↔
      ∃ cz : Color4, properTri ca cb cz = true := by
    simp only [List.any_eq_true]
    exact ⟨fun ⟨cz, _, hp⟩ => ⟨cz, hp⟩, fun ⟨cz, hp⟩ => ⟨cz, mem_fin4List cz, hp⟩⟩
  rw [← hlhs, h, bne_iff_ne]

theorem seedEdge_iff (u v z : Nat) (col : Nat → Color4) (huz : u ≠ z) (hvz : v ≠ z) :
    ValidProgColoring (seedEdge u v z) col ↔ col u ≠ col v := by
  dsimp only [seedEdge, ValidProgColoring]
  have hsimp : ∀ cz : Color4,
      properTri (updateCol col z cz u) (updateCol col z cz v) (updateCol col z cz z) =
        properTri (col u) (col v) cz := by
    intro cz; rw [updateCol_ne col cz huz, updateCol_ne col cz hvz, updateCol_same]
  simp only [hsimp]
  exact seedEdge_color4_iff (col u) (col v)

private theorem spokeGadget_color4_check :
    (allColor4Check fun ca cb cx cw =>
      !((cx == ca) || (cx == cb)) ||
      ((SingleRuleK3.fin4List.any fun cz => properTri ca cb cz && properTri cx cz cw) ==
        ((ca != cb) && (cx != cw)))) = true := by
  decide

private theorem spokeGadget_color4_iff {ca cb cx cw : Color4} (hcx : cx = ca ∨ cx = cb) :
    (∃ cz : Color4, properTri ca cb cz = true ∧ properTri cx cz cw = true) ↔
      (ca ≠ cb ∧ cx ≠ cw) := by
  have h := (allColor4Check_iff _).1 spokeGadget_color4_check ca cb cx cw
  have hcond : ((cx == ca) || (cx == cb)) = true := by
    rcases hcx with rfl | rfl <;> simp
  rw [hcond, Bool.not_true, Bool.false_or, beq_iff_eq] at h
  have hlhs : (SingleRuleK3.fin4List.any fun cz => properTri ca cb cz && properTri cx cz cw) = true ↔
      ∃ cz : Color4, properTri ca cb cz = true ∧ properTri cx cz cw = true := by
    simp only [List.any_eq_true, Bool.and_eq_true]
    exact ⟨fun ⟨cz, _, hp⟩ => ⟨cz, hp⟩, fun ⟨cz, hp⟩ => ⟨cz, mem_fin4List cz, hp⟩⟩
  rw [← hlhs, h]
  simp [Bool.and_eq_true, bne_iff_ne]

theorem traceMarkedProg_iff :
    ∀ (p : K3Prog) {forg : List Nat} {edges : List (Nat × Nat)},
      traceMarkedProg p = some (forg, edges) →
      (∀ h ∈ forg, h < 1000) ∧
      (∀ e ∈ edges, e.1 < 1000 ∧ e.2 < 1000) ∧
      (∀ col : Nat → Color4, ValidProgColoring p col ↔ ExistForg forg col (EdgesProper edges))
  | .seedK3 u v w, forg, edges, htr => by
      unfold traceMarkedProg at htr
      split_ifs at htr with hc
      simp only [Option.some.injEq, Prod.mk.injEq] at htr
      rcases htr with ⟨rfl, rfl⟩
      simp only [Bool.and_eq_true, Nat.blt_eq, bne_iff_ne] at hc
      rcases hc with ⟨⟨⟨⟨⟨hu, hv⟩, hw⟩, _⟩, _⟩, _⟩
      refine ⟨by simp, ?_, ?_⟩
      · intro e he
        simp only [List.mem_cons, List.not_mem_nil, or_false] at he
        rcases he with rfl | rfl | rfl <;> exact ⟨by assumption, by assumption⟩
      · intro col
        simp [ValidProgColoring, properTri, ExistForg, EdgesProper, Bool.and_eq_true, bne_iff_ne, and_assoc]
  | .glueK3 q a b w, forg, edges, htr => by
      unfold traceMarkedProg at htr
      split_ifs at htr with hc
      cases hq : traceMarkedProg q with
      | none => simp [hq] at htr
      | some fe =>
          rcases fe with ⟨forg0, edges0⟩
          rw [hq] at htr
          dsimp only at htr
          split_ifs at htr with hnf
          simp only [Option.some.injEq, Prod.mk.injEq] at htr
          rcases htr with ⟨hf_eq, he_eq⟩
          subst forg0; subst edges
          simp only [Bool.and_eq_true, Nat.blt_eq, bne_iff_ne] at hc
          rcases hc with ⟨⟨⟨⟨⟨ha, hb⟩, hw⟩, _⟩, _⟩, _⟩
          simp only [Bool.and_eq_true, Bool.not_eq_true'] at hnf
          rcases hnf with ⟨⟨hna, hnb⟩, hnw⟩
          obtain ⟨hf1000, he1000, ih⟩ := traceMarkedProg_iff q hq
          refine ⟨hf1000, ?_, ?_⟩
          · intro e he
            simp only [List.mem_cons] at he
            rcases he with rfl | rfl | rfl | he0
            · exact ⟨ha, hb⟩
            · exact ⟨hb, hw⟩
            · exact ⟨ha, hw⟩
            · exact he1000 e he0
          · intro col
            simp only [ValidProgColoring, ih col]
            have htri_iff : properTri (col a) (col b) (col w) = true ↔
                (col a ≠ col b ∧ col b ≠ col w ∧ col a ≠ col w) := by
              simp [properTri, Bool.and_eq_true, bne_iff_ne, and_assoc]
            rw [htri_iff, existForg_and_right forg col (R := fun c => c a ≠ c b ∧ c b ≠ c w ∧ c a ≠ c w)]
            · refine existForg_congr forg (fun _ _ => rfl) fun c1 c2 hc => ?_
              have hc_eq : ∀ u v, u < 1000 → v < 1000 → (c1 u ≠ c1 v ↔ c2 u ≠ c2 v) := by
                intro u v hu hv; rw [hc u hu, hc v hv]
              simp only [EdgesProper, List.mem_cons, forall_eq_or_imp]
              constructor
              · rintro ⟨he0, hab, hbw, haw⟩
                exact ⟨(hc_eq a b ha hb).1 hab, (hc_eq b w hb hw).1 hbw, (hc_eq a w ha hw).1 haw,
                  fun e he => (hc_eq e.1 e.2 (he1000 e he).1 (he1000 e he).2).1 (he0 e he)⟩
              · rintro ⟨hab, hbw, haw, he0⟩
                exact ⟨fun e he => (hc_eq e.1 e.2 (he1000 e he).1 (he1000 e he).2).2 (he0 e he),
                  (hc_eq a b ha hb).2 hab, (hc_eq b w hb hw).2 hbw, (hc_eq a w ha hw).2 haw⟩
            · intro h hh c ch
              have hha : a ≠ h := fun he => by subst he; rw [List.contains_iff_mem.2 hh] at hna; cases hna
              have hhb : b ≠ h := fun he => by subst he; rw [List.contains_iff_mem.2 hh] at hnb; cases hnb
              have hhw : w ≠ h := fun he => by subst he; rw [List.contains_iff_mem.2 hh] at hnw; cases hnw
              rw [updateCol_ne c ch hha, updateCol_ne c ch hhb, updateCol_ne c ch hhw]
  | .forgetVertex pInner h, forg, edges, htr => by
      unfold traceMarkedProg at htr
      by_cases h1000 : Nat.ble 1000 h = true
      · rw [ite_eq_left h1000] at htr
        have hh_ge : 1000 ≤ h := ble_iff.1 h1000
        cases pInner with
        | seedK3 u v z1 =>
            dsimp only at htr
            split_ifs at htr with hs
            simp only [Option.some.injEq, Prod.mk.injEq] at htr
            rcases htr with ⟨rfl, rfl⟩
            simp only [Bool.and_eq_true, Nat.blt_eq, beq_iff_eq, bne_iff_ne] at hs
            rcases hs with ⟨⟨⟨hz1, hu⟩, hv⟩, _⟩
            subst z1
            refine ⟨by simp, ?_, ?_⟩
            · intro e he
              simp only [List.mem_singleton] at he
              subst he; exact ⟨hu, hv⟩
            · intro col
              have hs_iff := seedEdge_iff u v h col (by omega) (by omega)
              unfold seedEdge at hs_iff
              rw [hs_iff]
              simp only [ExistForg, EdgesProper, List.mem_singleton, forall_eq]
        | forgetVertex _ _ => simp at htr
        | glueK3 pMid x z2 w =>
          cases pMid with
          | seedK3 _ _ _ => simp at htr
          | forgetVertex _ _ => simp at htr
          | glueK3 q a b z1 =>
            dsimp only at htr
            split_ifs at htr with hg
            cases hq : traceMarkedProg q with
            | none => simp [hq] at htr
            | some fe =>
              rcases fe with ⟨forg0, edges0⟩
              rw [hq] at htr
              dsimp only at htr
              split_ifs at htr with hnf
              simp only [Option.some.injEq, Prod.mk.injEq] at htr
              rcases htr with ⟨hf_eq, he_eq⟩
              subst forg0; subst edges
              simp only [Bool.and_eq_true, Bool.or_eq_true, Nat.blt_eq, beq_iff_eq, bne_iff_ne] at hg
              rcases hg with ⟨⟨⟨⟨⟨⟨⟨⟨hz1, hz2⟩, ha⟩, hb⟩, hx⟩, hw⟩, _⟩, _⟩, hxab⟩
              subst z1; subst z2
              simp only [Bool.and_eq_true, Bool.not_eq_true'] at hnf
              rcases hnf with ⟨⟨hna, hnb⟩, hnw⟩
              obtain ⟨hf1000, he1000, ih⟩ := traceMarkedProg_iff q hq
              refine ⟨hf1000, ?_, ?_⟩
              · intro e he
                simp only [List.mem_cons] at he
                rcases he with rfl | rfl | he0
                · exact ⟨ha, hb⟩
                · exact ⟨hx, hw⟩
                · exact he1000 e he0
              · intro col
                simp only [ValidProgColoring]
                have hq_indep : ∀ cz : Color4,
                    ValidProgColoring q (updateCol col h cz) ↔ ExistForg forg col (EdgesProper edges0) := by
                  intro cz
                  rw [ih (updateCol col h cz)]
                  refine existForg_congr forg ?_ fun c1 c2 hc => ?_
                  · intro v hv; exact updateCol_ne col cz (by omega)
                  · simp only [EdgesProper]
                    refine forall₂_congr fun e he => ?_
                    rw [hc e.1 (he1000 e he).1, hc e.2 (he1000 e he).2]
                have hstep : (∃ cz : Color4,
                    (ValidProgColoring q (updateCol col h cz) ∧
                      properTri (updateCol col h cz a) (updateCol col h cz b) (updateCol col h cz h) = true) ∧
                    properTri (updateCol col h cz x) (updateCol col h cz h) (updateCol col h cz w) = true) ↔
                    (ExistForg forg col (EdgesProper edges0) ∧ (col a ≠ col b ∧ col x ≠ col w)) := by
                  have hsimp : ∀ cz : Color4,
                      ((ValidProgColoring q (updateCol col h cz) ∧
                        properTri (updateCol col h cz a) (updateCol col h cz b) (updateCol col h cz h) = true) ∧
                      properTri (updateCol col h cz x) (updateCol col h cz h) (updateCol col h cz w) = true) ↔
                      (ExistForg forg col (EdgesProper edges0) ∧
                        (properTri (col a) (col b) cz = true ∧ properTri (col x) cz (col w) = true)) := by
                    intro cz
                    rw [hq_indep cz, updateCol_ne col cz (by omega : a ≠ h),
                        updateCol_ne col cz (by omega : b ≠ h), updateCol_ne col cz (by omega : x ≠ h),
                        updateCol_ne col cz (by omega : w ≠ h), updateCol_same, and_assoc]
                  simp only [hsimp, exists_and_left]
                  have hcx : col x = col a ∨ col x = col b := by
                    rcases hxab with rfl | rfl <;> [exact Or.inl rfl; exact Or.inr rfl]
                  rw [spokeGadget_color4_iff hcx]
                rw [hstep, existForg_and_right forg col (R := fun c => c a ≠ c b ∧ c x ≠ c w)]
                · refine existForg_congr forg (fun _ _ => rfl) fun c1 c2 hc => ?_
                  have hc_eq : ∀ u v, u < 1000 → v < 1000 → (c1 u ≠ c1 v ↔ c2 u ≠ c2 v) := by
                    intro u v hu hv; rw [hc u hu, hc v hv]
                  simp only [EdgesProper, List.mem_cons, forall_eq_or_imp]
                  constructor
                  · rintro ⟨he0, hab, hxw⟩
                    exact ⟨(hc_eq a b ha hb).1 hab, (hc_eq x w hx hw).1 hxw,
                      fun e he => (hc_eq e.1 e.2 (he1000 e he).1 (he1000 e he).2).1 (he0 e he)⟩
                  · rintro ⟨hab, hxw, he0⟩
                    exact ⟨fun e he => (hc_eq e.1 e.2 (he1000 e he).1 (he1000 e he).2).2 (he0 e he),
                      (hc_eq a b ha hb).2 hab, (hc_eq x w hx hw).2 hxw⟩
                · intro y hy c ch
                  have hya : a ≠ y := fun he => by subst he; rw [List.contains_iff_mem.2 hy] at hna; cases hna
                  have hyb : b ≠ y := fun he => by subst he; rw [List.contains_iff_mem.2 hy] at hnb; cases hnb
                  have hyw : w ≠ y := fun he => by subst he; rw [List.contains_iff_mem.2 hy] at hnw; cases hnw
                  have hyx : x ≠ y := by rcases hxab with rfl | rfl <;> assumption
                  rw [updateCol_ne c ch hya, updateCol_ne c ch hyb, updateCol_ne c ch hyx, updateCol_ne c ch hyw]
      · rw [ite_eq_right h1000] at htr
        have hh_lt : h < 1000 := by
          have hle : ¬ (1000 ≤ h) := mt ble_iff.2 h1000
          omega
        cases hq : traceMarkedProg pInner with
        | none => simp [hq] at htr
        | some fe =>
            rcases fe with ⟨forg0, edges0⟩
            rw [hq] at htr
            dsimp only at htr
            split_ifs at htr with hnf
            simp only [Option.some.injEq, Prod.mk.injEq] at htr
            rcases htr with ⟨rfl, rfl⟩
            obtain ⟨hf1000, he1000, ih⟩ := traceMarkedProg_iff pInner hq
            refine ⟨?_, he1000, ?_⟩
            · intro y hy
              rcases List.mem_cons.1 hy with rfl | hy0
              · exact hh_lt
              · exact hf1000 y hy0
            · intro col
              simp only [ValidProgColoring, ExistForg]
              exact exists_congr fun ch => ih (updateCol col h ch)

/-! ## 2. Port-Consistent Quotient Evaluation & Equivalence Helpers -/

def hasUndirEdge (edges : List (Nat × Nat)) (u v : Nat) : Bool :=
  edges.any fun (x, y) => (x == u && y == v) || (x == v && y == u)

theorem hasUndirEdge_sound {edges : List (Nat × Nat)} {col : Nat → Color4}
    (hE : EdgesProper edges col) {u v : Nat} (hh : hasUndirEdge edges u v = true) :
    col u ≠ col v := by
  unfold hasUndirEdge at hh
  rw [List.any_eq_true] at hh
  obtain ⟨⟨x, y⟩, hmem, hxy⟩ := hh
  have hne := hE (x, y) hmem
  simp only [Bool.or_eq_true, Bool.and_eq_true, beq_iff_eq] at hxy
  rcases hxy with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
  · exact hne
  · exact hne.symm

def portsConsistent : List (Nat × Color4) → Bool
  | [] => true
  | (q, c) :: rest =>
      rest.all (fun p => p.1 != q || p.2 == c) && portsConsistent rest

def portLookup (ports : List (Nat × Color4)) (q : Nat) : Color4 :=
  match ports.find? (fun p => p.1 == q) with
  | some (_, c) => c
  | none => 0

theorem portLookup_of_consistent :
    ∀ {ports : List (Nat × Color4)} (_hCons : portsConsistent ports = true)
      {q : Nat} {c : Color4} (_hMem : (q, c) ∈ ports),
      portLookup ports q = c
  | [], _, _, _, hMem => by cases hMem
  | (q0, c0) :: rest, hCons, q, c, hMem => by
      simp only [portsConsistent, Bool.and_eq_true, List.all_eq_true] at hCons
      unfold portLookup List.find?
      cases hqq : (q0 == q)
      · rcases List.mem_cons.1 hMem with heq | htl
        · rcases Prod.mk.inj heq with ⟨rfl, _⟩; simp at hqq
        · exact portLookup_of_consistent hCons.2 htl
      · rw [beq_iff_eq] at hqq; subst hqq
        rcases List.mem_cons.1 hMem with heq | htl
        · exact (Prod.mk.inj heq).2.symm
        · have hall := hCons.1 (q0, c) htl
          simp only [bne_self_eq_false, Bool.false_or, beq_iff_eq] at hall
          exact hall.symm

theorem portsConsistent_of_fn (f : Nat → Color4) :
    ∀ (qs : List Nat), portsConsistent (qs.map fun q => (q, f q)) = true
  | [] => rfl
  | q :: qs => by
      simp only [List.map_cons, portsConsistent, Bool.and_eq_true, List.all_eq_true, List.mem_map]
      refine ⟨?_, portsConsistent_of_fn f qs⟩
      rintro p ⟨q0, _, heq⟩
      subst heq
      by_cases h : q0 = q
      · subst h; simp
      · exact Bool.or_eq_true_iff.2 (Or.inl (bne_iff_ne.2 h))

/-! ## 3. All 4 Wheel-Sector Bimodules (`wheelDict4`) Synthesized from `seedK3` -/
def wheelBimod_0 : BimodAtomSpec :=
  { idName := "W_piv0", nTop := 0, nBot := 0, mLocal := 3,
    lu1 := 0, lv1 := 1, lu2 := 2, lv2 := 1,
    topAdj := #[#[], #[], #[]],
    botAdj := #[#[], #[], #[]],
    intAdj := #[#[1, 2], #[0, 2], #[0, 1]],
    canonTable := #[(0, #[0, 8704, 16448, 2176, 4352, 0, 16388, 2056, 4112, 8194, 0, 136, 272, 514, 68, 0])] }
def wheelBimod_1 : BimodAtomSpec :=
  { idName := "W_fan1", nTop := 1, nBot := 0, mLocal := 3,
    lu1 := 0, lv1 := 1, lu2 := 0, lv2 := 2,
    topAdj := #[#[], #[], #[0]],
    botAdj := #[#[], #[], #[]],
    intAdj := #[#[1, 2], #[0, 2], #[0, 1]],
    canonTable := #[(0, #[0, 12, 10, 6, 192, 0, 128, 64, 2560, 2048, 0, 512, 24576, 16384, 8192, 0])] }
def wheelBimod_2 : BimodAtomSpec :=
  { idName := "W_fan2", nTop := 2, nBot := 0, mLocal := 3,
    lu1 := 0, lv1 := 1, lu2 := 0, lv2 := 2,
    topAdj := #[#[], #[], #[0, 1]],
    botAdj := #[#[], #[], #[]],
    intAdj := #[#[1, 2], #[0, 2], #[0, 1]],
    canonTable := #[(4, #[0, 12, 8, 4, 192, 0, 128, 64, 2048, 2048, 0, 0, 16384, 16384, 0, 0])] }
def wheelBimod_3 : BimodAtomSpec :=
  { idName := "W_fan3", nTop := 3, nBot := 0, mLocal := 3,
    lu1 := 0, lv1 := 1, lu2 := 0, lv2 := 2,
    topAdj := #[#[], #[], #[0, 1, 2]],
    botAdj := #[#[], #[], #[]],
    intAdj := #[#[1, 2], #[0, 2], #[0, 1]],
    canonTable := #[(4, #[0, 12, 8, 4, 192, 0, 128, 64, 2048, 2048, 0, 0, 16384, 16384, 0, 0]), (36, #[0, 8, 8, 0, 128, 0, 128, 0, 2048, 2048, 0, 0, 0, 0, 0, 0])] }
def wheelDict4 : Array BimodAtomSpec :=
  #[wheelBimod_0, wheelBimod_1, wheelBimod_2, wheelBimod_3]

def k3prog_W_0 : K3Prog := .seedK3 0 1 2
def k3prog_W_1 : K3Prog := spokeGadgetFlex (.seedK3 0 1 2) 0 2 2 3 1000
def k3prog_W_2 : K3Prog := .glueK3 (spokeGadgetFlex (.seedK3 0 1 2) 0 2 2 3 1000) 2 3 4
def k3prog_W_3 : K3Prog := .glueK3 (.glueK3 (spokeGadgetFlex (.seedK3 0 1 2) 0 2 2 3 1000) 2 3 4) 2 4 5

def wheel4Progs : List (BimodAtomSpec × List Nat × K3Prog) :=
  [ (wheelBimod_0, [0, 1, 2, 1], k3prog_W_0),
    (wheelBimod_1, [0, 1, 0, 2, 3], k3prog_W_1),
    (wheelBimod_2, [0, 1, 0, 2, 3, 4], k3prog_W_2),
    (wheelBimod_3, [0, 1, 0, 2, 3, 4, 5], k3prog_W_3) ]

def wheelPortPairs (pts : List Nat) (nTop topCode : Nat) (cu1 cv1 cu2 cv2 : Color4) : List (Nat × Color4) :=
  [(pts.getD 0 0, cu1), (pts.getD 1 0, cv1), (pts.getD 2 0, cu2), (pts.getD 3 0, cv2)] ++
  (List.range nTop).map (fun s => (pts.getD (4 + s) 0, FastTangleExec.colFin topCode s))

def k3WheelHasExt (pts : List Nat) (p : K3Prog) (nTop topCode : Nat)
    (cu1 cv1 cu2 cv2 : Color4) : Bool :=
  let ports := wheelPortPairs pts nTop topCode cu1 cv1 cu2 cv2
  portsConsistent ports && SingleRuleK3.acceptsColoring p (portLookup ports)

def checkWheelBimodCover (M : BimodAtomSpec) (pts : List Nat) (p : K3Prog) : Bool :=
  let topAdjL := M.topAdj.toList.map Array.toList
  let intAdjL := M.intAdj.toList.map Array.toList
  startsFromSeedK3 p &&
  (M.nBot == 0) &&
  (M.mLocal == 3) &&
  (M.topAdj.size == 3) && (M.botAdj.size == 3) && (M.intAdj.size == 3) &&
  ((List.range 3).all fun a => (M.botAdj[a]!).toList.isEmpty) &&
  Nat.blt M.lu1 3 && Nat.blt M.lv1 3 && Nat.blt M.lu2 3 && Nat.blt M.lv2 3 &&
  ((List.range 3).all fun a =>
    (topAdjL.getD a []).all (fun t => Nat.blt t M.nTop) &&
    (intAdjL.getD a []).all (fun b => Nat.blt b 3 && (b != a) && (intAdjL.getD b []).contains a)) &&
  (pts.length == 4 + M.nTop) &&
  (pts.getD 0 9999 == M.lu1) && (pts.getD 1 9999 == M.lv1) &&
  (pts.getD 2 9999 == M.lu2) && (pts.getD 3 9999 == M.lv2) &&
  ((List.range M.nTop).all fun s => pts.getD (4 + s) 9999 == 3 + s) &&
  ((List.range 3).all fun a => a == M.lu1 || a == M.lv1 || a == M.lu2 || a == M.lv2) &&
  match traceMarkedProg p with
  | none => false
  | some (forg, edges) =>
      forg.isEmpty &&
      ((List.range 3).all fun a =>
        ((topAdjL.getD a []).all fun t => hasUndirEdge edges a (3 + t)) &&
        ((intAdjL.getD a []).all fun b => Nat.ble a b || hasUndirEdge edges b a)) &&
      (edges.all fun (x, y) =>
        (Nat.blt x 3 && Nat.blt y 3 &&
          ((Nat.blt x y && (intAdjL.getD y []).contains x) ||
           (Nat.blt y x && (intAdjL.getD x []).contains y))) ||
        (Nat.blt x 3 && (topAdjL.getD x []).any (fun t => 3 + t == y)) ||
        (Nat.blt y 3 && (topAdjL.getD y []).any (fun t => 3 + t == x)) ||
        ((List.range (M.nTop - 1)).any fun s =>
          (x == 3 + s && y == 3 + s + 1) || (x == 3 + s + 1 && y == 3 + s)))

def checkWheelAtomValidFromK3 (M : BimodAtomSpec) (pts : List Nat) (p : K3Prog) : Bool :=
  checkWheelBimodCover M pts p &&
  decide (M.mLocal ≤ M.topAdj.size) && decide (M.mLocal ≤ M.botAdj.size) &&
  decide (M.lu1 < M.mLocal) && decide (M.lv1 < M.mLocal) &&
  decide (M.lu2 < M.mLocal) && decide (M.lv2 < M.mLocal) &&
  (List.range M.mLocal).all (fun a =>
    (M.topAdj[a]!).toList.all (· < M.nTop) && (M.botAdj[a]!).toList.all (· < M.nBot)) &&
  (List.range M.canonTable.size).all (fun idx =>
    let (wCan, arrNat) := M.canonTable[idx]!
    isProperBimodPair M.nTop M.nBot wCan &&
    Perm4.fin4All fun cu1 => Perm4.fin4All fun cv1 =>
      Perm4.fin4All fun cu2 => Perm4.fin4All fun cv2 =>
        !transOfArr16 arrNat cu1 cv1 cu2 cv2 ||
        k3WheelHasExt pts p M.nTop wCan cu1 cv1 cu2 cv2) &&
  (allCanonArcs (M.nTop + M.nBot)).all (fun wCan =>
    if !isProperBimodPair M.nTop M.nBot wCan then true
    else
      let noExt := Perm4.fin4All fun cu1 => Perm4.fin4All fun cv1 =>
        Perm4.fin4All fun cu2 => Perm4.fin4All fun cv2 =>
          !k3WheelHasExt pts p M.nTop wCan cu1 cv1 cu2 cv2
      if noExt then true
      else match bsearch M.canonTable wCan with
        | some (_, arrGot) =>
            Perm4.fin4All fun cu1 => Perm4.fin4All fun cv1 =>
              Perm4.fin4All fun cu2 => Perm4.fin4All fun cv2 =>
                !k3WheelHasExt pts p M.nTop wCan cu1 cv1 cu2 cv2 ||
                transOfArr16 arrGot cu1 cv1 cu2 cv2
        | none => false)

theorem wheel4_checked_from_seedK3 :
    (wheel4Progs.all fun (M, pts, p) => checkWheelAtomValidFromK3 M pts p) = true := by
  decide +kernel

private theorem fin4All_iff (pred : FastTangleExec.Col4 → Bool) :
    FastTangleExec.Perm4.fin4All pred = true ↔ ∀ c : FastTangleExec.Col4, pred c = true := by
  unfold FastTangleExec.Perm4.fin4All
  simp only [Bool.and_eq_true]
  constructor
  · rintro ⟨⟨⟨h0, h1⟩, h2⟩, h3⟩ ⟨v, hv⟩
    rcases (show v = 0 ∨ v = 1 ∨ v = 2 ∨ v = 3 by omega) with rfl | rfl | rfl | rfl <;> assumption
  · intro h; exact ⟨⟨⟨h 0, h 1⟩, h 2⟩, h 3⟩

private theorem list_getD_eq_getElem {α : Type} (xs : List α) (i : Nat) (d : α) (hi : i < xs.length) :
    xs.getD i d = xs[i] := by
  rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hi, Option.getD_some]

private theorem k3WheelHasExt_eq_bimodHasExt {M : BimodAtomSpec} {pts : List Nat} {p : K3Prog}
    (hCov : checkWheelBimodCover M pts p = true)
    {wCan : Nat} (hProp : isProperBimodPair M.nTop M.nBot wCan = true)
    (cu1 cv1 cu2 cv2 : Color4) :
    k3WheelHasExt pts p M.nTop wCan cu1 cv1 cu2 cv2 =
      FastTangleExec.bimodHasExt M [] [] [] wCan (FastTangleExec.code (fun s => FastTangleExec.col wCan (M.nTop + s)) M.nBot)
        cu1 cv1 cu2 cv2 := by
  unfold checkWheelBimodCover at hCov
  cases htr : traceMarkedProg p with
  | none => simp [htr] at hCov
  | some fe =>
    rcases fe with ⟨forg, edges⟩
    rw [htr] at hCov
    dsimp only at hCov
    repeat rw [Bool.and_eq_true] at hCov
    repeat rw [and_assoc] at hCov
    rcases hCov with ⟨_, hbot0, hm3, htsz, hbsz, hisz, hbot_emp, hlu1, hlv1, hlu2, hlv2,
      hadj_wf, hpts_len, hp0, hp1, hp2, hp3, hpt_top, hall_poles, hforg_emp, hfwd, hconv⟩
    replace hbot0 := beq_iff_eq.1 hbot0
    replace hm3 := beq_iff_eq.1 hm3
    replace htsz := beq_iff_eq.1 htsz
    replace hbsz := beq_iff_eq.1 hbsz
    replace hisz := beq_iff_eq.1 hisz
    replace hlu1 := blt_iff.1 hlu1
    replace hlv1 := blt_iff.1 hlv1
    replace hlu2 := blt_iff.1 hlu2
    replace hlv2 := blt_iff.1 hlv2
    replace hpts_len := beq_iff_eq.1 hpts_len
    replace hp0 := beq_iff_eq.1 hp0
    replace hp1 := beq_iff_eq.1 hp1
    replace hp2 := beq_iff_eq.1 hp2
    replace hp3 := beq_iff_eq.1 hp3
    replace hforg_emp := List.isEmpty_iff.1 hforg_emp
    subst hforg_emp
    obtain ⟨_, _, htr_iff⟩ := traceMarkedProg_iff p htr
    have hp0' : pts.getD 0 0 = M.lu1 := by
      rw [list_getD_eq_getElem pts 0 0 (by omega), ← list_getD_eq_getElem pts 0 9999 (by omega), hp0]
    have hp1' : pts.getD 1 0 = M.lv1 := by
      rw [list_getD_eq_getElem pts 1 0 (by omega), ← list_getD_eq_getElem pts 1 9999 (by omega), hp1]
    have hp2' : pts.getD 2 0 = M.lu2 := by
      rw [list_getD_eq_getElem pts 2 0 (by omega), ← list_getD_eq_getElem pts 2 9999 (by omega), hp2]
    have hp3' : pts.getD 3 0 = M.lv2 := by
      rw [list_getD_eq_getElem pts 3 0 (by omega), ← list_getD_eq_getElem pts 3 9999 (by omega), hp3]
    have hpt_s : ∀ s < M.nTop, pts.getD (4 + s) 0 = 3 + s := by
      intro s hs
      have h := beq_iff_eq.1 (List.all_eq_true.1 hpt_top s (List.mem_range.2 hs))
      rw [list_getD_eq_getElem pts (4 + s) 0 (by omega), ← list_getD_eq_getElem pts (4 + s) 9999 (by omega), h]
    rw [← FastTangleBridge.bimodHasExt_eq, Bool.eq_iff_iff]
    unfold k3WheelHasExt
    simp only [Bool.and_eq_true, SingleRuleK3.evalK3Prog_iff_validColoring, htr_iff, ExistForg]
    let topAdjL := M.topAdj.toList.map Array.toList
    let intAdjL := M.intAdj.toList.map Array.toList
    constructor
    · rintro ⟨hCons, hEdges⟩
      let col := portLookup (wheelPortPairs pts M.nTop wCan cu1 cv1 cu2 cv2)
      have hmem0 : (M.lu1, cu1) ∈ wheelPortPairs pts M.nTop wCan cu1 cv1 cu2 cv2 := by
        unfold wheelPortPairs; rw [hp0']; exact List.mem_append_left _ List.mem_cons_self
      have hmem1 : (M.lv1, cv1) ∈ wheelPortPairs pts M.nTop wCan cu1 cv1 cu2 cv2 := by
        unfold wheelPortPairs; rw [hp1']; exact List.mem_append_left _ (List.mem_cons_of_mem _ List.mem_cons_self)
      have hmem2 : (M.lu2, cu2) ∈ wheelPortPairs pts M.nTop wCan cu1 cv1 cu2 cv2 := by
        unfold wheelPortPairs; rw [hp2']; exact List.mem_append_left _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self))
      have hmem3 : (M.lv2, cv2) ∈ wheelPortPairs pts M.nTop wCan cu1 cv1 cu2 cv2 := by
        unfold wheelPortPairs; rw [hp3']
        exact List.mem_append_left _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self)))
      have hc0 : col M.lu1 = cu1 := portLookup_of_consistent hCons hmem0
      have hc1 : col M.lv1 = cv1 := portLookup_of_consistent hCons hmem1
      have hc2 : col M.lu2 = cu2 := portLookup_of_consistent hCons hmem2
      have hc3 : col M.lv2 = cv2 := portLookup_of_consistent hCons hmem3
      have hct : ∀ t < M.nTop, col (3 + t) = TangleEngine.colFin wCan t := by
        intro t ht
        have hm : (3 + t, FastTangleExec.colFin wCan t) ∈ wheelPortPairs pts M.nTop wCan cu1 cv1 cu2 cv2 := by
          unfold wheelPortPairs
          apply List.mem_append_right
          rw [List.mem_map]
          exact ⟨t, List.mem_range.2 ht, by rw [hpt_s t ht]⟩
        exact portLookup_of_consistent hCons hm
      have hBV : TangleEngine.BimodValidCol M.toTE [] [] [] wCan
          (FastTangleExec.code (fun s => FastTangleExec.col wCan (M.nTop + s)) M.nBot) col := by
        refine ⟨?_, ?_, ?_⟩
        · intro a ha t ht
          dsimp only [FastTangleExec.BimodAtomSpec.toTE] at ha ht
          have ha3 : a < 3 := by omega
          have hfa := List.all_eq_true.1 hfwd a (List.mem_range.2 ha3)
          simp only [Bool.and_eq_true] at hfa
          have hget : topAdjL.getD a [] = (M.topAdj[a]'(by omega)).toList := by
            rw [list_getD_eq_getElem topAdjL a [] (by simp [topAdjL]; omega)]; simp [topAdjL]
          have ht_mem : t ∈ topAdjL.getD a [] := by
            rw [hget, Array.mem_toList_iff]; rw [getElem!_pos _ a (by omega)] at ht; exact ht
          have hed := List.all_eq_true.1 hfa.1 t ht_mem
          have hwf_a := List.all_eq_true.1 hadj_wf a (List.mem_range.2 ha3)
          simp only [Bool.and_eq_true] at hwf_a
          have ht_lt : t < M.nTop := blt_iff.1 (List.all_eq_true.1 hwf_a.1 t ht_mem)
          have hne : col a ≠ col (3 + t) := hasUndirEdge_sound hEdges hed
          rw [hct t ht_lt] at hne
          exact ⟨fun hc => by simp at hc, fun _ => hne.symm⟩
        · intro a ha t ht
          dsimp only [FastTangleExec.BimodAtomSpec.toTE] at ha ht
          have ha3 : a < 3 := by omega
          have hemp := List.isEmpty_iff.1 (List.all_eq_true.1 hbot_emp a (List.mem_range.2 ha3))
          rw [getElem!_pos _ a (by omega)] at hemp ht
          have ht' := Array.mem_toList_iff.2 ht
          rw [hemp] at ht'; simp at ht'
        · intro a ha b hb hba
          dsimp only [FastTangleExec.BimodAtomSpec.toTE] at ha hb
          have ha3 : a < 3 := by omega
          have hfa := List.all_eq_true.1 hfwd a (List.mem_range.2 ha3)
          simp only [Bool.and_eq_true] at hfa
          have hget : intAdjL.getD a [] = (M.intAdj[a]'(by omega)).toList := by
            rw [list_getD_eq_getElem intAdjL a [] (by simp [intAdjL]; omega)]; simp [intAdjL]
          have hb_mem : b ∈ intAdjL.getD a [] := by
            rw [hget, Array.mem_toList_iff]; rw [getElem!_pos _ a (by omega)] at hb; exact hb
          have hed := List.all_eq_true.1 hfa.2 b hb_mem
          have hbf : Nat.ble a b = false := by cases h : Nat.ble a b with | false => rfl | true => exfalso; have := ble_iff.1 h; omega
          rw [hbf, Bool.false_or] at hed
          exact ⟨fun hc => by simp at hc, fun _ => hasUndirEdge_sound hEdges hed⟩
      rw [← hc0, ← hc1, ← hc2, ← hc3]
      exact TangleEngine.bimodHasExt_complete M.toTE [] [] [] wCan _ col hBV
        (by dsimp [FastTangleExec.BimodAtomSpec.toTE]; omega)
        (by dsimp [FastTangleExec.BimodAtomSpec.toTE]; omega)
        (by dsimp [FastTangleExec.BimodAtomSpec.toTE]; omega)
        (by dsimp [FastTangleExec.BimodAtomSpec.toTE]; omega)
    · intro hExt
      obtain ⟨cols, e1, e2, e3, e4, hBV⟩ := TangleEngine.bimodHasExt_sound M.toTE [] [] [] wCan _
        cu1 cv1 cu2 cv2
        (by dsimp [FastTangleExec.BimodAtomSpec.toTE]; omega)
        (by dsimp [FastTangleExec.BimodAtomSpec.toTE]; omega)
        (by dsimp [FastTangleExec.BimodAtomSpec.toTE]; omega)
        (by dsimp [FastTangleExec.BimodAtomSpec.toTE]; omega) hExt
      dsimp only [FastTangleExec.BimodAtomSpec.toTE] at e1 e2 e3 e4
      let f : Nat → Color4 := fun v =>
        if v < 3 then cols v else FastTangleExec.colFin wCan (v - 3)
      have hports_eq : wheelPortPairs pts M.nTop wCan cu1 cv1 cu2 cv2 =
          ([pts.getD 0 0, pts.getD 1 0, pts.getD 2 0, pts.getD 3 0] ++
           (List.range M.nTop).map (fun s => pts.getD (4 + s) 0)).map (fun q => (q, f q)) := by
        unfold wheelPortPairs
        rw [List.map_append]
        congr 1
        · simp only [List.map_cons, List.map_nil, f, hp0', hp1', hp2', hp3',
            ite_eq_left hlu1, ite_eq_left hlv1, ite_eq_left hlu2, ite_eq_left hlv2, e1, e2, e3, e4]
        · rw [List.map_map]
          apply List.map_congr_left
          intro s hs
          have hs_lt := List.mem_range.1 hs
          simp only [Function.comp_apply, hpt_s s hs_lt, f]
          have hnlt : ¬ (3 + s < 3) := by omega
          simp [hnlt]
      have hCons : portsConsistent (wheelPortPairs pts M.nTop wCan cu1 cv1 cu2 cv2) = true := by
        rw [hports_eq]; exact portsConsistent_of_fn f _
      refine ⟨hCons, ?_⟩
      have hpl_int : ∀ a < 3, portLookup (wheelPortPairs pts M.nTop wCan cu1 cv1 cu2 cv2) a = cols a := by
        intro a ha
        have hp_cases := List.all_eq_true.1 hall_poles a (List.mem_range.2 ha)
        simp only [Bool.or_eq_true, beq_iff_eq] at hp_cases
        rcases hp_cases with ((rfl | rfl) | rfl) | rfl
        · rw [portLookup_of_consistent hCons (by unfold wheelPortPairs; rw [hp0']; exact List.mem_append_left _ List.mem_cons_self), e1]
        · rw [portLookup_of_consistent hCons (by unfold wheelPortPairs; rw [hp1']; exact List.mem_append_left _ (List.mem_cons_of_mem _ List.mem_cons_self)), e2]
        · rw [portLookup_of_consistent hCons (by unfold wheelPortPairs; rw [hp2']; exact List.mem_append_left _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self))), e3]
        · rw [portLookup_of_consistent hCons (by unfold wheelPortPairs; rw [hp3']; exact List.mem_append_left _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self)))), e4]
      have hpl_top : ∀ s < M.nTop, portLookup (wheelPortPairs pts M.nTop wCan cu1 cv1 cu2 cv2) (3 + s) =
          TangleEngine.colFin wCan s := by
        intro s hs
        apply portLookup_of_consistent hCons
        unfold wheelPortPairs; apply List.mem_append_right; rw [List.mem_map]
        exact ⟨s, List.mem_range.2 hs, by rw [hpt_s s hs]; rfl⟩
      intro ⟨x, y⟩ hmem
      have hall_e := List.all_eq_true.1 hconv (x, y) hmem
      dsimp only at hall_e
      simp only [Bool.or_eq_true, Bool.and_eq_true, List.any_eq_true, List.mem_range,
        Nat.blt_eq, beq_iff_eq] at hall_e
      rcases hall_e with ((⟨⟨hx3, hy3⟩, hxy_int⟩ | ⟨hx3, t, ht_mem, hty⟩) | ⟨hy3, t, ht_mem, htx⟩) | ⟨s, hs_lt, hs_eq⟩
      · rw [hpl_int x hx3, hpl_int y hy3]
        rcases hxy_int with ⟨hxy, hmem_ia⟩ | ⟨hyx, hmem_ia⟩
        · have hget : intAdjL.getD y [] = (M.intAdj[y]'(by omega)).toList := by
            rw [list_getD_eq_getElem intAdjL y [] (by simp [intAdjL]; omega)]; simp [intAdjL]
          have hx_in : x ∈ (M.toTE).intAdj[y]! := by
            dsimp [FastTangleExec.BimodAtomSpec.toTE]
            rw [getElem!_pos _ y (by omega), ← Array.mem_toList_iff, ← hget]
            exact List.contains_iff_mem.1 hmem_ia
          exact (hBV.2.2 y (by dsimp [FastTangleExec.BimodAtomSpec.toTE]; omega) x hx_in hxy).2 rfl
        · have hget : intAdjL.getD x [] = (M.intAdj[x]'(by omega)).toList := by
            rw [list_getD_eq_getElem intAdjL x [] (by simp [intAdjL]; omega)]; simp [intAdjL]
          have hy_in : y ∈ (M.toTE).intAdj[x]! := by
            dsimp [FastTangleExec.BimodAtomSpec.toTE]
            rw [getElem!_pos _ x (by omega), ← Array.mem_toList_iff, ← hget]
            exact List.contains_iff_mem.1 hmem_ia
          exact Ne.symm ((hBV.2.2 x (by dsimp [FastTangleExec.BimodAtomSpec.toTE]; omega) y hy_in hyx).2 rfl)
      · subst hty
        have hwf_x := List.all_eq_true.1 hadj_wf x (List.mem_range.2 hx3)
        simp only [Bool.and_eq_true] at hwf_x
        have ht_lt : t < M.nTop := blt_iff.1 (List.all_eq_true.1 hwf_x.1 t ht_mem)
        rw [hpl_int x hx3, hpl_top t ht_lt]
        have hget : topAdjL.getD x [] = (M.topAdj[x]'(by omega)).toList := by
          rw [list_getD_eq_getElem topAdjL x [] (by simp [topAdjL]; omega)]; simp [topAdjL]
        have ht_in : t ∈ (M.toTE).topAdj[x]! := by
          dsimp [FastTangleExec.BimodAtomSpec.toTE]
          rw [getElem!_pos _ x (by omega), ← Array.mem_toList_iff, ← hget]; exact ht_mem
        exact Ne.symm ((hBV.1 x (by dsimp [FastTangleExec.BimodAtomSpec.toTE]; omega) t ht_in).2 rfl)
      · subst htx
        have hwf_y := List.all_eq_true.1 hadj_wf y (List.mem_range.2 hy3)
        simp only [Bool.and_eq_true] at hwf_y
        have ht_lt : t < M.nTop := blt_iff.1 (List.all_eq_true.1 hwf_y.1 t ht_mem)
        rw [hpl_int y hy3, hpl_top t ht_lt]
        have hget : topAdjL.getD y [] = (M.topAdj[y]'(by omega)).toList := by
          rw [list_getD_eq_getElem topAdjL y [] (by simp [topAdjL]; omega)]; simp [topAdjL]
        have ht_in : t ∈ (M.toTE).topAdj[y]! := by
          dsimp [FastTangleExec.BimodAtomSpec.toTE]
          rw [getElem!_pos _ y (by omega), ← Array.mem_toList_iff, ← hget]; exact ht_mem
        exact (hBV.1 y (by dsimp [FastTangleExec.BimodAtomSpec.toTE]; omega) t ht_in).2 rfl
      · simp only [FastTangleExec.isProperBimodPair, Bool.and_eq_true, List.all_eq_true,
          List.mem_range, bne_iff_ne] at hProp
        have hne_col := hProp.1 s hs_lt
        have h3s : 3 + s + 1 = 3 + (s + 1) := by omega
        rcases hs_eq with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
        · dsimp only
          rw [h3s, hpl_top s (by omega), hpl_top (s + 1) (by omega)]
          exact fun he => hne_col (congrArg Fin.val he)
        · dsimp only
          rw [h3s, hpl_top (s + 1) (by omega), hpl_top s (by omega)]
          exact fun he => hne_col (congrArg Fin.val he.symm)

private theorem checkWheelAtomValidFromK3_imp_valid {M : BimodAtomSpec} {pts : List Nat} {p : K3Prog}
    (h : checkWheelAtomValidFromK3 M pts p = true) :
    FastTangleExec.checkBimodAtomValid M = true := by
  unfold checkWheelAtomValidFromK3 at h
  simp only [Bool.and_eq_true, and_assoc] at h
  obtain ⟨hCov, hb1, hb2, hb3, hb4, hb5, hb6, hbounds, hSound, hComp⟩ := h
  unfold FastTangleExec.checkBimodAtomValid
  simp only [Bool.and_eq_true, and_assoc]
  refine ⟨hb1, hb2, hb3, hb4, hb5, hb6, ?_, ?_, ?_⟩
  · rw [List.all_eq_true] at hbounds ⊢
    intro a ha
    have hb_a := hbounds a ha
    simp only [Bool.and_eq_true, List.all_eq_true, Array.all_eq_true, Array.mem_toList_iff] at hb_a ⊢
    exact ⟨fun i hi => hb_a.1 _ (Array.getElem_mem hi), fun i hi => hb_a.2 _ (Array.getElem_mem hi)⟩
  · rw [List.all_eq_true] at hSound ⊢
    intro idx hidx
    have hs := hSound idx hidx
    rw [Bool.and_eq_true] at hs
    rcases hs with ⟨hProp, hs4⟩
    simp only [fin4All_iff] at hs4 ⊢
    intro cu1 cv1 cu2 cv2
    rw [← k3WheelHasExt_eq_bimodHasExt hCov hProp cu1 cv1 cu2 cv2]
    exact hs4 cu1 cv1 cu2 cv2
  · rw [List.all_eq_true] at hComp ⊢
    intro wCan hw
    have hc := hComp wCan hw
    by_cases hp : (!FastTangleExec.isProperBimodPair M.nTop M.nBot wCan) = true
    · simp [hp]
    · simp only [Bool.not_eq_true'] at hp
      have hp_t : FastTangleExec.isProperBimodPair M.nTop M.nBot wCan = true := by
        cases h0 : FastTangleExec.isProperBimodPair M.nTop M.nBot wCan <;> simp_all
      have heq_ext : ∀ cu1 cv1 cu2 cv2,
          FastTangleExec.bimodHasExt M [] [] [] wCan
            (FastTangleExec.code (fun s => FastTangleExec.col wCan (M.nTop + s)) M.nBot) cu1 cv1 cu2 cv2 =
            k3WheelHasExt pts p M.nTop wCan cu1 cv1 cu2 cv2 :=
        fun cu1 cv1 cu2 cv2 => (k3WheelHasExt_eq_bimodHasExt hCov hp_t cu1 cv1 cu2 cv2).symm
      simp only [heq_ext]
      exact hc

/-- **Pure Deductive Wheel Dictionary Validity from `seedK3` (`0` `native_decide`, `0` DFS)**:
All `4` single-triangle 4-strand wheel-sector bimodules satisfy `checkBimodAtomValid = true`
deductively from `SingleRuleK3.K3Prog.seedK3`. -/
theorem wheelDict4_valid_from_seedK3 :
    wheelDict4.all FastTangleExec.checkBimodAtomValid = true := by
  have hall := List.all_eq_true.1 wheel4_checked_from_seedK3
  have v0 := checkWheelAtomValidFromK3_imp_valid (hall (wheelBimod_0, [0, 1, 2, 1], k3prog_W_0) (by simp [wheel4Progs]))
  have v1 := checkWheelAtomValidFromK3_imp_valid (hall (wheelBimod_1, [0, 1, 0, 2, 3], k3prog_W_1) (by simp [wheel4Progs]))
  have v2 := checkWheelAtomValidFromK3_imp_valid (hall (wheelBimod_2, [0, 1, 0, 2, 3, 4], k3prog_W_2) (by simp [wheel4Progs]))
  have v3 := checkWheelAtomValidFromK3_imp_valid (hall (wheelBimod_3, [0, 1, 0, 2, 3, 4, 5], k3prog_W_3) (by simp [wheel4Progs]))
  rw [Array.all_eq_true]
  intro i hi
  have hi4 : i < 4 := by simpa [wheelDict4] using hi
  rcases (show i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 by omega) with rfl | rfl | rfl | rfl
  · exact v0
  · exact v1
  · exact v2
  · exact v3

/-! ## 4. Marked C-Quotient `K3Prog` Dictionary (`mdict200` = `17 L + 144 M + 39 R`) -/

structure MarkedCapK3Spec where
  atomIdx : Nat
  tau : Bool
  eqR : List (Nat × Nat)
  eqI : List (Nat × Nat)
  nQ : Nat
  qMap : Array Nat
  repMap : Array Nat
  prog : K3Prog
deriving Inhabited

structure MarkedBimodK3Spec where
  atomIdx : Nat
  tau : Bool
  eqT : List (Nat × Nat)
  eqB : List (Nat × Nat)
  eqI : List (Nat × Nat)
  nQ : Nat
  qMap : Array Nat
  repMap : Array Nat
  prog : K3Prog
deriving Inhabited

structure MarkedK3Dict where
  capsL : Array MarkedCapK3Spec
  bimods : Array MarkedBimodK3Spec
  capsR : Array MarkedCapK3Spec
deriving Inhabited
private def mCapL_prog_0 : K3Prog :=
  let p0 := SingleRuleK3.K3Prog.seedK3 0 1 3
  let p1 := SingleRuleK3.K3Prog.glueK3 p0 0 3 4
  let p2 := SingleRuleK3.K3Prog.glueK3 p1 0 4 5
  let p3 := SingleRuleK3.K3Prog.glueK3 p2 0 5 6
  let p4 := SingleRuleK3.K3Prog.glueK3 p3 0 6 7
  let p5 := SingleRuleK3.K3Prog.glueK3 p4 1 3 2
  p5

private def mCapL_0 : MarkedCapK3Spec :=
  { atomIdx := 0, tau := false, eqR := [], eqI := [(0, 2)],
    nQ := 8, qMap := #[0, 1, 0, 2, 3, 4, 5, 6, 7], repMap := #[0, 1, 3, 4, 5, 6, 7, 8], prog := mCapL_prog_0 }
private def mCapL_prog_1 : K3Prog :=
  let p0 := SingleRuleK3.K3Prog.seedK3 0 1 2
  let p1 := SingleRuleK3.K3Prog.glueK3 p0 0 2 5
  let p2 := SingleRuleK3.K3Prog.glueK3 p1 1 2 4
  let p3 := SingleRuleK3.K3Prog.glueK3 p2 1 4 3
  let p4 := SingleRuleK3.K3Prog.glueK3 p3 2 4 5
  let p5 := spokeGadgetFlex p4 0 1 0 6 1000
  let p6 := SingleRuleK3.K3Prog.glueK3 p5 0 6 7
  let p7 := SingleRuleK3.K3Prog.forgetVertex p6 2
  p7

private def mCapL_1 : MarkedCapK3Spec :=
  { atomIdx := 0, tau := false, eqR := [(3, 0)], eqI := [],
    nQ := 8, qMap := #[0, 1, 2, 3, 4, 5, 0, 6, 7], repMap := #[0, 1, 2, 3, 4, 5, 7, 8], prog := mCapL_prog_1 }
private def mCapL_prog_2 : K3Prog :=
  let p0 := SingleRuleK3.K3Prog.seedK3 0 1 2
  let p1 := SingleRuleK3.K3Prog.glueK3 p0 0 2 5
  let p2 := SingleRuleK3.K3Prog.glueK3 p1 1 2 4
  let p3 := SingleRuleK3.K3Prog.glueK3 p2 1 4 3
  let p4 := SingleRuleK3.K3Prog.glueK3 p3 2 4 5
  let p5 := spokeGadgetFlex p4 0 1 0 6 1000
  let p6 := SingleRuleK3.K3Prog.forgetVertex p5 2
  p6

private def mCapL_2 : MarkedCapK3Spec :=
  { atomIdx := 0, tau := false, eqR := [(3, 0), (5, 0)], eqI := [],
    nQ := 7, qMap := #[0, 1, 2, 3, 4, 5, 0, 6, 0], repMap := #[0, 1, 2, 3, 4, 5, 7], prog := mCapL_prog_2 }
private def mCapL_prog_3 : K3Prog :=
  let p0 := SingleRuleK3.K3Prog.seedK3 0 1 2
  let p1 := SingleRuleK3.K3Prog.glueK3 p0 0 2 6
  let p2 := SingleRuleK3.K3Prog.glueK3 p1 1 2 4
  let p3 := SingleRuleK3.K3Prog.glueK3 p2 1 4 3
  let p4 := SingleRuleK3.K3Prog.glueK3 p3 2 4 5
  let p5 := SingleRuleK3.K3Prog.glueK3 p4 2 5 6
  let p6 := spokeGadgetFlex p5 0 1 0 7 1000
  let p7 := SingleRuleK3.K3Prog.forgetVertex p6 2
  p7

private def mCapL_3 : MarkedCapK3Spec :=
  { atomIdx := 0, tau := false, eqR := [(4, 0)], eqI := [],
    nQ := 8, qMap := #[0, 1, 2, 3, 4, 5, 6, 0, 7], repMap := #[0, 1, 2, 3, 4, 5, 6, 8], prog := mCapL_prog_3 }
private def mCapL_prog_4 : K3Prog :=
  let p0 := SingleRuleK3.K3Prog.seedK3 0 1 2
  let p1 := SingleRuleK3.K3Prog.glueK3 p0 0 2 6
  let p2 := SingleRuleK3.K3Prog.glueK3 p1 0 6 7
  let p3 := SingleRuleK3.K3Prog.glueK3 p2 1 2 4
  let p4 := SingleRuleK3.K3Prog.glueK3 p3 1 4 3
  let p5 := SingleRuleK3.K3Prog.glueK3 p4 2 4 5
  let p6 := SingleRuleK3.K3Prog.glueK3 p5 2 5 6
  let p7 := SingleRuleK3.K3Prog.forgetVertex p6 2
  p7

private def mCapL_4 : MarkedCapK3Spec :=
  { atomIdx := 0, tau := false, eqR := [(5, 0)], eqI := [],
    nQ := 8, qMap := #[0, 1, 2, 3, 4, 5, 6, 7, 0], repMap := #[0, 1, 2, 3, 4, 5, 6, 7], prog := mCapL_prog_4 }
private def mCapL_prog_5 : K3Prog :=
  let p0 := SingleRuleK3.K3Prog.seedK3 0 1 2
  let p1 := SingleRuleK3.K3Prog.glueK3 p0 0 2 3
  let p2 := SingleRuleK3.K3Prog.glueK3 p1 0 3 4
  let p3 := SingleRuleK3.K3Prog.glueK3 p2 0 4 5
  let p4 := SingleRuleK3.K3Prog.glueK3 p3 0 5 6
  p4

private def mCapL_5 : MarkedCapK3Spec :=
  { atomIdx := 1, tau := false, eqR := [], eqI := [(0, 2)],
    nQ := 7, qMap := #[0, 1, 0, 2, 3, 4, 5, 6], repMap := #[0, 1, 3, 4, 5, 6, 7], prog := mCapL_prog_5 }
private def mCapL_prog_6 : K3Prog :=
  let p0 := SingleRuleK3.K3Prog.seedK3 0 1 4
  let p1 := SingleRuleK3.K3Prog.glueK3 p0 0 4 5
  let p2 := SingleRuleK3.K3Prog.glueK3 p1 0 5 6
  let p3 := SingleRuleK3.K3Prog.glueK3 p2 1 4 3
  let p4 := SingleRuleK3.K3Prog.glueK3 p3 1 3 2
  p4

private def mCapL_6 : MarkedCapK3Spec :=
  { atomIdx := 1, tau := false, eqR := [], eqI := [(1, 2)],
    nQ := 7, qMap := #[0, 1, 1, 2, 3, 4, 5, 6], repMap := #[0, 1, 3, 4, 5, 6, 7], prog := mCapL_prog_6 }
private def mCapL_prog_7 : K3Prog :=
  let p0 := SingleRuleK3.K3Prog.seedK3 0 1 2
  let p1 := SingleRuleK3.K3Prog.glueK3 p0 0 1 3
  let p2 := SingleRuleK3.K3Prog.glueK3 p1 0 2 3
  let p3 := SingleRuleK3.K3Prog.glueK3 p2 0 3 4
  let p4 := SingleRuleK3.K3Prog.glueK3 p3 0 4 5
  let p5 := SingleRuleK3.K3Prog.forgetVertex p4 1
  p5

private def mCapL_7 : MarkedCapK3Spec :=
  { atomIdx := 1, tau := false, eqR := [(0, 1)], eqI := [(0, 1)],
    nQ := 6, qMap := #[0, 0, 1, 0, 2, 3, 4, 5], repMap := #[0, 2, 4, 5, 6, 7], prog := mCapL_prog_7 }
private def mCapL_prog_8 : K3Prog :=
  let p0 := SingleRuleK3.K3Prog.seedK3 0 1 2
  let p1 := SingleRuleK3.K3Prog.glueK3 p0 0 1 3
  let p2 := SingleRuleK3.K3Prog.glueK3 p1 0 2 3
  let p3 := spokeGadgetFlex p2 0 1 0 4 1000
  let p4 := SingleRuleK3.K3Prog.forgetVertex p3 2
  p4

private def mCapL_8 : MarkedCapK3Spec :=
  { atomIdx := 1, tau := false, eqR := [(2, 0), (4, 0), (0, 1)], eqI := [],
    nQ := 5, qMap := #[0, 1, 2, 1, 3, 0, 4, 0], repMap := #[0, 1, 2, 4, 6], prog := mCapL_prog_8 }
private def mCapL_prog_9 : K3Prog :=
  let p0 := SingleRuleK3.K3Prog.seedK3 0 1 2
  let p1 := SingleRuleK3.K3Prog.glueK3 p0 0 2 5
  let p2 := SingleRuleK3.K3Prog.glueK3 p1 1 2 3
  let p3 := SingleRuleK3.K3Prog.glueK3 p2 2 3 4
  let p4 := SingleRuleK3.K3Prog.glueK3 p3 2 4 5
  let p5 := spokeGadgetFlex p4 0 1 0 6 1000
  let p6 := SingleRuleK3.K3Prog.forgetVertex p5 2
  p6

private def mCapL_9 : MarkedCapK3Spec :=
  { atomIdx := 1, tau := false, eqR := [(3, 0)], eqI := [],
    nQ := 7, qMap := #[0, 1, 2, 3, 4, 5, 0, 6], repMap := #[0, 1, 2, 3, 4, 5, 7], prog := mCapL_prog_9 }
private def mCapL_prog_10 : K3Prog :=
  let p0 := SingleRuleK3.K3Prog.seedK3 0 1 2
  let p1 := SingleRuleK3.K3Prog.glueK3 p0 0 1 4
  let p2 := SingleRuleK3.K3Prog.glueK3 p1 0 4 5
  let p3 := SingleRuleK3.K3Prog.glueK3 p2 1 2 3
  let p4 := SingleRuleK3.K3Prog.glueK3 p3 1 3 4
  let p5 := SingleRuleK3.K3Prog.forgetVertex p4 1
  p5

private def mCapL_10 : MarkedCapK3Spec :=
  { atomIdx := 1, tau := false, eqR := [(4, 0)], eqI := [(0, 1)],
    nQ := 6, qMap := #[0, 0, 1, 2, 3, 4, 5, 0], repMap := #[0, 2, 3, 4, 5, 6], prog := mCapL_prog_10 }
private def mCapL_prog_11 : K3Prog :=
  let p0 := SingleRuleK3.K3Prog.seedK3 0 1 3
  let p1 := SingleRuleK3.K3Prog.glueK3 p0 0 3 4
  let p2 := SingleRuleK3.K3Prog.glueK3 p1 0 4 5
  let p3 := SingleRuleK3.K3Prog.glueK3 p2 0 5 6
  let p4 := SingleRuleK3.K3Prog.glueK3 p3 1 3 2
  p4

private def mCapL_11 : MarkedCapK3Spec :=
  { atomIdx := 2, tau := false, eqR := [], eqI := [(0, 2)],
    nQ := 7, qMap := #[0, 1, 0, 2, 3, 4, 5, 6], repMap := #[0, 1, 3, 4, 5, 6, 7], prog := mCapL_prog_11 }
private def mCapL_prog_12 : K3Prog :=
  let p0 := SingleRuleK3.K3Prog.seedK3 0 1 2
  let p1 := SingleRuleK3.K3Prog.glueK3 p0 0 1 4
  let p2 := SingleRuleK3.K3Prog.glueK3 p1 0 4 5
  let p3 := SingleRuleK3.K3Prog.glueK3 p2 1 2 3
  let p4 := SingleRuleK3.K3Prog.glueK3 p3 1 3 4
  let p5 := SingleRuleK3.K3Prog.forgetVertex p4 1
  p5

private def mCapL_12 : MarkedCapK3Spec :=
  { atomIdx := 2, tau := false, eqR := [(0, 1)], eqI := [(0, 1)],
    nQ := 6, qMap := #[0, 0, 1, 0, 2, 3, 4, 5], repMap := #[0, 2, 4, 5, 6, 7], prog := mCapL_prog_12 }
private def mCapL_prog_13 : K3Prog :=
  let p0 := SingleRuleK3.K3Prog.seedK3 0 1 3
  let p1 := SingleRuleK3.K3Prog.glueK3 p0 0 1 4
  let p2 := SingleRuleK3.K3Prog.glueK3 p1 0 3 2
  let p3 := SingleRuleK3.K3Prog.glueK3 p2 0 3 4
  let p4 := spokeGadgetFlex p3 0 1 0 5 1000
  let p5 := SingleRuleK3.K3Prog.forgetVertex p4 1
  p5

private def mCapL_13 : MarkedCapK3Spec :=
  { atomIdx := 2, tau := false, eqR := [(3, 0)], eqI := [(0, 1)],
    nQ := 6, qMap := #[0, 0, 1, 2, 3, 4, 0, 5], repMap := #[0, 2, 3, 4, 5, 7], prog := mCapL_prog_13 }
private def mCapL_prog_14 : K3Prog :=
  let p0 := SingleRuleK3.K3Prog.seedK3 0 1 2
  let p1 := SingleRuleK3.K3Prog.glueK3 p0 0 2 6
  let p2 := SingleRuleK3.K3Prog.glueK3 p1 1 2 4
  let p3 := SingleRuleK3.K3Prog.glueK3 p2 1 4 3
  let p4 := SingleRuleK3.K3Prog.glueK3 p3 2 4 5
  let p5 := SingleRuleK3.K3Prog.glueK3 p4 2 5 6
  let p6 := SingleRuleK3.K3Prog.forgetVertex p5 2
  p6

private def mCapL_14 : MarkedCapK3Spec :=
  { atomIdx := 2, tau := false, eqR := [(4, 0)], eqI := [],
    nQ := 7, qMap := #[0, 1, 2, 3, 4, 5, 6, 0], repMap := #[0, 1, 2, 3, 4, 5, 6], prog := mCapL_prog_14 }
private def mCapL_prog_15 : K3Prog :=
  let p0 := SingleRuleK3.K3Prog.seedK3 0 1 3
  let p1 := SingleRuleK3.K3Prog.glueK3 p0 0 1 5
  let p2 := SingleRuleK3.K3Prog.glueK3 p1 0 3 2
  let p3 := SingleRuleK3.K3Prog.glueK3 p2 0 5 6
  let p4 := SingleRuleK3.K3Prog.glueK3 p3 0 6 7
  let p5 := SingleRuleK3.K3Prog.glueK3 p4 1 3 4
  let p6 := SingleRuleK3.K3Prog.glueK3 p5 1 4 5
  let p7 := SingleRuleK3.K3Prog.forgetVertex p6 1
  p7

private def mCapL_15 : MarkedCapK3Spec :=
  { atomIdx := 3, tau := false, eqR := [(0, 1)], eqI := [(0, 1)],
    nQ := 8, qMap := #[0, 0, 1, 0, 2, 3, 4, 5, 6, 7], repMap := #[0, 2, 4, 5, 6, 7, 8, 9], prog := mCapL_prog_15 }
private def mCapL_prog_16 : K3Prog :=
  let p0 := SingleRuleK3.K3Prog.seedK3 0 1 2
  let p1 := SingleRuleK3.K3Prog.glueK3 p0 0 1 4
  let p2 := SingleRuleK3.K3Prog.glueK3 p1 0 2 4
  let p3 := spokeGadgetFlex p2 0 1 0 5 1000
  let p4 := spokeGadgetFlex p3 1 0 1 3 1001
  let p5 := SingleRuleK3.K3Prog.forgetVertex p4 2
  p5

private def mCapL_16 : MarkedCapK3Spec :=
  { atomIdx := 3, tau := false, eqR := [(4, 0), (6, 0), (0, 1), (2, 1)], eqI := [],
    nQ := 6, qMap := #[0, 1, 2, 1, 3, 1, 4, 0, 5, 0], repMap := #[0, 1, 2, 4, 6, 8], prog := mCapL_prog_16 }
private def mBimod_prog_0 : K3Prog :=
  let p0 := SingleRuleK3.K3Prog.seedK3 0 1 5
  let p1 := SingleRuleK3.K3Prog.glueK3 p0 1 5 4
  let p2 := SingleRuleK3.K3Prog.glueK3 p1 1 4 3
  let p3 := spokeGadgetFlex p2 0 1 0 2 1000
  p3

private def mBimod_0 : MarkedBimodK3Spec :=
  { atomIdx := 0, tau := false, eqT := [], eqB := [], eqI := [(0, 1)],
    nQ := 6, qMap := #[0, 0, 1, 2, 3, 4, 5], repMap := #[0, 2, 3, 4, 5, 6], prog := mBimod_prog_0 }
private def mBimod_prog_1 : K3Prog :=
  let p0 := SingleRuleK3.K3Prog.seedK3 0 1 5
  let p1 := SingleRuleK3.K3Prog.glueK3 p0 0 5 4
  let p2 := SingleRuleK3.K3Prog.glueK3 p1 0 4 3
  let p3 := spokeGadgetFlex p2 0 1 0 2 1000
  p3

private def mBimod_1 : MarkedBimodK3Spec :=
  { atomIdx := 0, tau := false, eqT := [], eqB := [], eqI := [(0, 2)],
    nQ := 6, qMap := #[0, 1, 0, 2, 3, 4, 5], repMap := #[0, 1, 3, 4, 5, 6], prog := mBimod_prog_1 }
private def mBimod_prog_2 : K3Prog :=
  let p0 := SingleRuleK3.K3Prog.seedK3 1 3 4
  let p1 := SingleRuleK3.K3Prog.glueK3 p0 1 4 5
  let p2 := spokeGadgetFlex p1 1 3 1 0 1000
  let p3 := spokeGadgetFlex p2 0 1 0 2 1001
  p3

private def mBimod_2 : MarkedBimodK3Spec :=
  { atomIdx := 0, tau := false, eqT := [], eqB := [], eqI := [(1, 2)],
    nQ := 6, qMap := #[0, 1, 1, 2, 3, 4, 5], repMap := #[0, 1, 3, 4, 5, 6], prog := mBimod_prog_2 }
private def mBimod_prog_3 : K3Prog :=
  let p0 := SingleRuleK3.K3Prog.seedK3 0 1 4
  let p1 := SingleRuleK3.K3Prog.glueK3 p0 1 4 3
  let p2 := spokeGadgetFlex p1 0 1 0 2 1000
  p2

private def mBimod_3 : MarkedBimodK3Spec :=
  { atomIdx := 0, tau := false, eqT := [], eqB := [(0, 2)], eqI := [(0, 1)],
    nQ := 5, qMap := #[0, 0, 1, 2, 1, 3, 4], repMap := #[0, 2, 3, 5, 6], prog := mBimod_prog_3 }
private def mBimod_prog_4 : K3Prog :=
  let p0 := SingleRuleK3.K3Prog.seedK3 0 1 4
  let p1 := SingleRuleK3.K3Prog.glueK3 p0 0 4 3
  let p2 := spokeGadgetFlex p1 0 1 0 2 1000
  p2

private def mBimod_4 : MarkedBimodK3Spec :=
  { atomIdx := 0, tau := false, eqT := [], eqB := [(0, 2)], eqI := [(0, 2)],
    nQ := 5, qMap := #[0, 1, 0, 2, 0, 3, 4], repMap := #[0, 1, 3, 5, 6], prog := mBimod_prog_4 }
private def mBimod_prog_5 : K3Prog :=
  let p0 := seedEdge 0 1 2000
  let p1 := spokeGadgetFlex p0 0 1 0 2 1000
  let p2 := spokeGadgetFlex p1 0 1 0 3 1001
  p2

private def mBimod_5 : MarkedBimodK3Spec :=
  { atomIdx := 0, tau := false, eqT := [], eqB := [(0, 2), (2, 2)], eqI := [(0, 2)],
    nQ := 4, qMap := #[0, 1, 0, 2, 0, 3, 0], repMap := #[0, 1, 3, 5], prog := mBimod_prog_5 }
private def mBimod_prog_6 : K3Prog :=
  let p0 := SingleRuleK3.K3Prog.seedK3 0 1 2
  let p1 := SingleRuleK3.K3Prog.glueK3 p0 1 2 5
  let p2 := SingleRuleK3.K3Prog.glueK3 p1 2 5 4
  let p3 := spokeGadgetFlex p2 0 1 0 3 1000
  p3

private def mBimod_6 : MarkedBimodK3Spec :=
  { atomIdx := 0, tau := false, eqT := [], eqB := [(2, 1)], eqI := [],
    nQ := 6, qMap := #[0, 1, 2, 3, 4, 5, 1], repMap := #[0, 1, 2, 3, 4, 5], prog := mBimod_prog_6 }
private def mBimod_prog_7 : K3Prog :=
  let p0 := SingleRuleK3.K3Prog.seedK3 0 1 4
  let p1 := SingleRuleK3.K3Prog.glueK3 p0 1 4 3
  let p2 := spokeGadgetFlex p1 0 1 0 2 1000
  p2

private def mBimod_7 : MarkedBimodK3Spec :=
  { atomIdx := 0, tau := false, eqT := [], eqB := [(2, 1)], eqI := [(0, 1)],
    nQ := 5, qMap := #[0, 0, 1, 2, 3, 4, 0], repMap := #[0, 2, 3, 4, 5], prog := mBimod_prog_7 }
private def mBimod_prog_8 : K3Prog :=
  let p0 := SingleRuleK3.K3Prog.seedK3 0 1 4
  let p1 := SingleRuleK3.K3Prog.glueK3 p0 0 4 3
  let p2 := spokeGadgetFlex p1 0 1 0 2 1000
  p2

private def mBimod_8 : MarkedBimodK3Spec :=
  { atomIdx := 0, tau := false, eqT := [], eqB := [(2, 1)], eqI := [(0, 2)],
    nQ := 5, qMap := #[0, 1, 0, 2, 3, 4, 1], repMap := #[0, 1, 3, 4, 5], prog := mBimod_prog_8 }
private def mBimod_prog_9 : K3Prog :=
  let p0 := SingleRuleK3.K3Prog.seedK3 0 1 3
  let p1 := spokeGadgetFlex p0 0 1 0 2 1000
  p1

private def mBimod_9 : MarkedBimodK3Spec :=
  { atomIdx := 0, tau := false, eqT := [], eqB := [(2, 1), (0, 2)], eqI := [(0, 1)],
    nQ := 4, qMap := #[0, 0, 1, 2, 1, 3, 0], repMap := #[0, 2, 3, 5], prog := mBimod_prog_9 }
private def mBimod_prog_10 : K3Prog :=
  let p0 := SingleRuleK3.K3Prog.seedK3 0 1 3
  let p1 := spokeGadgetFlex p0 0 1 0 2 1000
  p1

private def mBimod_10 : MarkedBimodK3Spec :=
  { atomIdx := 0, tau := false, eqT := [], eqB := [(2, 1), (0, 2)], eqI := [(0, 2)],
    nQ := 4, qMap := #[0, 1, 0, 2, 0, 3, 1], repMap := #[0, 1, 3, 5], prog := mBimod_prog_10 }
private def mBimod_prog_11 : K3Prog :=
  let p0 := SingleRuleK3.K3Prog.seedK3 0 3 4
  let p1 := spokeGadgetFlex p0 0 3 0 1 1000
  let p2 := spokeGadgetFlex p1 0 1 0 2 1001
  p2

private def mBimod_11 : MarkedBimodK3Spec :=
  { atomIdx := 0, tau := false, eqT := [], eqB := [(2, 2)], eqI := [(0, 2)],
    nQ := 5, qMap := #[0, 1, 0, 2, 3, 4, 0], repMap := #[0, 1, 3, 4, 5], prog := mBimod_prog_11 }
private def mBimod_prog_12 : K3Prog :=
  let p0 := SingleRuleK3.K3Prog.seedK3 0 1 4
  let p1 := SingleRuleK3.K3Prog.glueK3 p0 0 4 3
  let p2 := SingleRuleK3.K3Prog.glueK3 p1 0 3 2
  p2

private def mBimod_12 : MarkedBimodK3Spec :=
  { atomIdx := 0, tau := false, eqT := [(0, 0)], eqB := [], eqI := [(0, 2)],
    nQ := 5, qMap := #[0, 1, 0, 0, 2, 3, 4], repMap := #[0, 1, 4, 5, 6], prog := mBimod_prog_12 }
private def mBimod_prog_13 : K3Prog :=
  let p0 := SingleRuleK3.K3Prog.seedK3 0 1 3
  let p1 := SingleRuleK3.K3Prog.glueK3 p0 1 3 2
  p1

private def mBimod_13 : MarkedBimodK3Spec :=
  { atomIdx := 0, tau := false, eqT := [(0, 0)], eqB := [(0, 2)], eqI := [(0, 1)],
    nQ := 4, qMap := #[0, 0, 1, 0, 1, 2, 3], repMap := #[0, 2, 5, 6], prog := mBimod_prog_13 }
private def mBimod_prog_14 : K3Prog :=
  let p0 := SingleRuleK3.K3Prog.seedK3 0 1 3
  let p1 := SingleRuleK3.K3Prog.glueK3 p0 0 3 2
  p1

private def mBimod_14 : MarkedBimodK3Spec :=
  { atomIdx := 0, tau := false, eqT := [(0, 0)], eqB := [(2, 1)], eqI := [(0, 2)],
    nQ := 4, qMap := #[0, 1, 0, 0, 2, 3, 1], repMap := #[0, 1, 4, 5], prog := mBimod_prog_14 }
private def mBimod_prog_15 : K3Prog :=
  let p0 := SingleRuleK3.K3Prog.seedK3 0 1 2
  let p1 := SingleRuleK3.K3Prog.glueK3 p0 1 2 3
  let p2 := SingleRuleK3.K3Prog.glueK3 p1 1 3 4
  let p3 := spokeGadgetFlex p2 0 1 0 5 1000
  p3

private def mBimod_15 : MarkedBimodK3Spec :=
  { atomIdx := 0, tau := true, eqT := [], eqB := [], eqI := [(0, 1)],
    nQ := 6, qMap := #[0, 0, 1, 2, 3, 4, 5], repMap := #[0, 2, 3, 4, 5, 6], prog := mBimod_prog_15 }
private def mBimod_prog_16 : K3Prog :=
  let p0 := SingleRuleK3.K3Prog.seedK3 0 1 2
  let p1 := SingleRuleK3.K3Prog.glueK3 p0 0 2 3
  let p2 := SingleRuleK3.K3Prog.glueK3 p1 0 3 4
  let p3 := spokeGadgetFlex p2 0 1 0 5 1000
  p3

private def mBimod_16 : MarkedBimodK3Spec :=
  { atomIdx := 0, tau := true, eqT := [], eqB := [], eqI := [(0, 2)],
    nQ := 6, qMap := #[0, 1, 0, 2, 3, 4, 5], repMap := #[0, 1, 3, 4, 5, 6], prog := mBimod_prog_16 }
private def mBimod_prog_17 : K3Prog :=
  let p0 := SingleRuleK3.K3Prog.seedK3 1 2 3
  let p1 := SingleRuleK3.K3Prog.glueK3 p0 1 3 4
  let p2 := spokeGadgetFlex p1 1 2 1 0 1000
  let p3 := spokeGadgetFlex p2 0 1 0 5 1001
  p3

private def mBimod_17 : MarkedBimodK3Spec :=
  { atomIdx := 0, tau := true, eqT := [], eqB := [], eqI := [(1, 2)],
    nQ := 6, qMap := #[0, 1, 1, 2, 3, 4, 5], repMap := #[0, 1, 3, 4, 5, 6], prog := mBimod_prog_17 }
private def mBimod_prog_18 : K3Prog :=
  let p0 := SingleRuleK3.K3Prog.seedK3 0 1 2
  let p1 := SingleRuleK3.K3Prog.glueK3 p0 1 2 3
  let p2 := SingleRuleK3.K3Prog.glueK3 p1 1 3 4
  p2

private def mBimod_18 : MarkedBimodK3Spec :=
  { atomIdx := 0, tau := true, eqT := [], eqB := [(0, 0)], eqI := [(0, 1)],
    nQ := 5, qMap := #[0, 0, 1, 2, 3, 4, 0], repMap := #[0, 2, 3, 4, 5], prog := mBimod_prog_18 }
private def mBimod_prog_19 : K3Prog :=
  let p0 := SingleRuleK3.K3Prog.seedK3 0 1 2
  let p1 := SingleRuleK3.K3Prog.glueK3 p0 0 2 3
  let p2 := SingleRuleK3.K3Prog.glueK3 p1 0 3 4
  p2

private def mBimod_19 : MarkedBimodK3Spec :=
  { atomIdx := 0, tau := true, eqT := [], eqB := [(0, 0)], eqI := [(0, 2)],
    nQ := 5, qMap := #[0, 1, 0, 2, 3, 4, 0], repMap := #[0, 1, 3, 4, 5], prog := mBimod_prog_19 }
private def mBimod_prog_20 : K3Prog :=
  let p0 := SingleRuleK3.K3Prog.seedK3 1 2 3
  let p1 := SingleRuleK3.K3Prog.glueK3 p0 1 3 4
  let p2 := spokeGadgetFlex p1 1 2 1 0 1000
  p2

private def mBimod_20 : MarkedBimodK3Spec :=
  { atomIdx := 0, tau := true, eqT := [], eqB := [(0, 0)], eqI := [(1, 2)],
    nQ := 5, qMap := #[0, 1, 1, 2, 3, 4, 0], repMap := #[0, 1, 3, 4, 5], prog := mBimod_prog_20 }
private def mBimod_prog_21 : K3Prog :=
  let p0 := SingleRuleK3.K3Prog.seedK3 0 1 2
  let p1 := SingleRuleK3.K3Prog.glueK3 p0 1 2 3
  let p2 := SingleRuleK3.K3Prog.glueK3 p1 2 3 4
  let p3 := spokeGadgetFlex p2 0 1 0 5 1000
  p3

private def mBimod_21 : MarkedBimodK3Spec :=
  { atomIdx := 0, tau := true, eqT := [(0, 1)], eqB := [], eqI := [],
    nQ := 6, qMap := #[0, 1, 2, 1, 3, 4, 5], repMap := #[0, 1, 2, 4, 5, 6], prog := mBimod_prog_21 }
private def mBimod_prog_22 : K3Prog :=
  let p0 := SingleRuleK3.K3Prog.seedK3 0 1 2
  let p1 := SingleRuleK3.K3Prog.glueK3 p0 1 2 3
  let p2 := spokeGadgetFlex p1 0 1 0 4 1000
  p2

private def mBimod_22 : MarkedBimodK3Spec :=
  { atomIdx := 0, tau := true, eqT := [(0, 1)], eqB := [], eqI := [(0, 1)],
    nQ := 5, qMap := #[0, 0, 1, 0, 2, 3, 4], repMap := #[0, 2, 4, 5, 6], prog := mBimod_prog_22 }
private def mBimod_prog_23 : K3Prog :=
  let p0 := SingleRuleK3.K3Prog.seedK3 0 1 2
  let p1 := SingleRuleK3.K3Prog.glueK3 p0 0 2 3
  let p2 := spokeGadgetFlex p1 0 1 0 4 1000
  p2

private def mBimod_23 : MarkedBimodK3Spec :=
  { atomIdx := 0, tau := true, eqT := [(0, 1)], eqB := [], eqI := [(0, 2)],
    nQ := 5, qMap := #[0, 1, 0, 1, 2, 3, 4], repMap := #[0, 1, 4, 5, 6], prog := mBimod_prog_23 }
private def mBimod_prog_24 : K3Prog :=
  let p0 := SingleRuleK3.K3Prog.seedK3 0 1 2
  let p1 := SingleRuleK3.K3Prog.glueK3 p0 1 2 3
  let p2 := SingleRuleK3.K3Prog.glueK3 p1 2 3 4
  p2

private def mBimod_24 : MarkedBimodK3Spec :=
  { atomIdx := 0, tau := true, eqT := [(0, 1)], eqB := [(0, 0)], eqI := [],
    nQ := 5, qMap := #[0, 1, 2, 1, 3, 4, 0], repMap := #[0, 1, 2, 4, 5], prog := mBimod_prog_24 }
private def mBimod_prog_25 : K3Prog :=
  let p0 := SingleRuleK3.K3Prog.seedK3 0 1 2
  let p1 := spokeGadgetFlex p0 0 1 0 3 1000
  p1

private def mBimod_25 : MarkedBimodK3Spec :=
  { atomIdx := 0, tau := true, eqT := [(0, 1), (2, 2)], eqB := [], eqI := [(0, 1)],
    nQ := 4, qMap := #[0, 0, 1, 0, 2, 1, 3], repMap := #[0, 2, 4, 6], prog := mBimod_prog_25 }
private def mBimod_prog_26 : K3Prog :=
  let p0 := SingleRuleK3.K3Prog.seedK3 0 2 3
  let p1 := spokeGadgetFlex p0 0 2 0 1 1000
  let p2 := spokeGadgetFlex p1 0 1 0 4 1001
  p2

private def mBimod_26 : MarkedBimodK3Spec :=
  { atomIdx := 0, tau := true, eqT := [(0, 2)], eqB := [], eqI := [(0, 2)],
    nQ := 5, qMap := #[0, 1, 0, 0, 2, 3, 4], repMap := #[0, 1, 4, 5, 6], prog := mBimod_prog_26 }
private def mBimod_prog_27 : K3Prog :=
  let p0 := SingleRuleK3.K3Prog.seedK3 0 2 3
  let p1 := spokeGadgetFlex p0 0 2 0 1 1000
  p1

private def mBimod_27 : MarkedBimodK3Spec :=
  { atomIdx := 0, tau := true, eqT := [(0, 2)], eqB := [(0, 0)], eqI := [(0, 2)],
    nQ := 4, qMap := #[0, 1, 0, 0, 2, 3, 0], repMap := #[0, 1, 4, 5], prog := mBimod_prog_27 }
private def mBimod_prog_28 : K3Prog :=
  let p0 := SingleRuleK3.K3Prog.seedK3 0 1 2
  let p1 := spokeGadgetFlex p0 0 1 0 4 1000
  let p2 := spokeGadgetFlex p1 2 0 2 3 1001
  p2

private def mBimod_28 : MarkedBimodK3Spec :=
  { atomIdx := 0, tau := true, eqT := [(0, 2), (2, 2)], eqB := [], eqI := [],
    nQ := 5, qMap := #[0, 1, 2, 2, 3, 2, 4], repMap := #[0, 1, 2, 4, 6], prog := mBimod_prog_28 }
private def mBimod_prog_29 : K3Prog :=
  let p0 := seedEdge 0 1 2000
  let p1 := spokeGadgetFlex p0 0 1 0 2 1000
  let p2 := spokeGadgetFlex p1 0 1 0 3 1001
  p2

private def mBimod_29 : MarkedBimodK3Spec :=
  { atomIdx := 0, tau := true, eqT := [(0, 2), (2, 2)], eqB := [], eqI := [(0, 2)],
    nQ := 4, qMap := #[0, 1, 0, 0, 2, 0, 3], repMap := #[0, 1, 4, 6], prog := mBimod_prog_29 }
private def mBimod_prog_30 : K3Prog :=
  let p0 := SingleRuleK3.K3Prog.seedK3 0 1 2
  let p1 := SingleRuleK3.K3Prog.glueK3 p0 1 2 3
  let p2 := SingleRuleK3.K3Prog.glueK3 p1 2 3 4
  let p3 := spokeGadgetFlex p2 0 1 0 5 1000
  p3

private def mBimod_30 : MarkedBimodK3Spec :=
  { atomIdx := 0, tau := true, eqT := [(2, 2)], eqB := [], eqI := [],
    nQ := 6, qMap := #[0, 1, 2, 3, 4, 2, 5], repMap := #[0, 1, 2, 3, 4, 6], prog := mBimod_prog_30 }
private def mBimod_prog_31 : K3Prog :=
  let p0 := SingleRuleK3.K3Prog.seedK3 0 1 2
  let p1 := SingleRuleK3.K3Prog.glueK3 p0 1 2 3
  let p2 := spokeGadgetFlex p1 0 1 0 4 1000
  p2

private def mBimod_31 : MarkedBimodK3Spec :=
  { atomIdx := 0, tau := true, eqT := [(2, 2)], eqB := [], eqI := [(0, 1)],
    nQ := 5, qMap := #[0, 0, 1, 2, 3, 1, 4], repMap := #[0, 2, 3, 4, 6], prog := mBimod_prog_31 }
private def mBimod_prog_32 : K3Prog :=
  let p0 := SingleRuleK3.K3Prog.seedK3 0 1 2
  let p1 := SingleRuleK3.K3Prog.glueK3 p0 0 2 3
  let p2 := spokeGadgetFlex p1 0 1 0 4 1000
  p2

private def mBimod_32 : MarkedBimodK3Spec :=
  { atomIdx := 0, tau := true, eqT := [(2, 2)], eqB := [], eqI := [(0, 2)],
    nQ := 5, qMap := #[0, 1, 0, 2, 3, 0, 4], repMap := #[0, 1, 3, 4, 6], prog := mBimod_prog_32 }
private def mBimod_prog_33 : K3Prog :=
  let p0 := SingleRuleK3.K3Prog.seedK3 0 1 2
  let p1 := SingleRuleK3.K3Prog.glueK3 p0 1 2 3
  p1

private def mBimod_33 : MarkedBimodK3Spec :=
  { atomIdx := 0, tau := true, eqT := [(2, 2)], eqB := [(0, 0)], eqI := [(0, 1)],
    nQ := 4, qMap := #[0, 0, 1, 2, 3, 1, 0], repMap := #[0, 2, 3, 4], prog := mBimod_prog_33 }
private def mBimod_prog_34 : K3Prog :=
  let p0 := SingleRuleK3.K3Prog.seedK3 0 1 4
  let p1 := SingleRuleK3.K3Prog.glueK3 p0 1 4 3
  let p2 := spokeGadgetFlex p1 0 1 0 2 1000
  p2

private def mBimod_34 : MarkedBimodK3Spec :=
  { atomIdx := 1, tau := false, eqT := [], eqB := [], eqI := [(0, 1)],
    nQ := 5, qMap := #[0, 0, 1, 2, 3, 4], repMap := #[0, 2, 3, 4, 5], prog := mBimod_prog_34 }
private def mBimod_prog_35 : K3Prog :=
  let p0 := SingleRuleK3.K3Prog.seedK3 0 1 4
  let p1 := SingleRuleK3.K3Prog.glueK3 p0 0 4 3
  let p2 := spokeGadgetFlex p1 0 1 0 2 1000
  p2

private def mBimod_35 : MarkedBimodK3Spec :=
  { atomIdx := 1, tau := false, eqT := [], eqB := [], eqI := [(0, 2)],
    nQ := 5, qMap := #[0, 1, 0, 2, 3, 4], repMap := #[0, 1, 3, 4, 5], prog := mBimod_prog_35 }
private def mBimod_prog_36 : K3Prog :=
  let p0 := SingleRuleK3.K3Prog.seedK3 1 3 4
  let p1 := spokeGadgetFlex p0 1 3 1 0 1000
  let p2 := spokeGadgetFlex p1 0 1 0 2 1001
  p2

private def mBimod_36 : MarkedBimodK3Spec :=
  { atomIdx := 1, tau := false, eqT := [], eqB := [], eqI := [(1, 2)],
    nQ := 5, qMap := #[0, 1, 1, 2, 3, 4], repMap := #[0, 1, 3, 4, 5], prog := mBimod_prog_36 }
private def mBimod_prog_37 : K3Prog :=
  let p0 := SingleRuleK3.K3Prog.seedK3 0 1 2
  let p1 := SingleRuleK3.K3Prog.glueK3 p0 1 2 4
  let p2 := spokeGadgetFlex p1 0 1 0 3 1000
  p2

private def mBimod_37 : MarkedBimodK3Spec :=
  { atomIdx := 1, tau := false, eqT := [], eqB := [(0, 2)], eqI := [],
    nQ := 5, qMap := #[0, 1, 2, 3, 2, 4], repMap := #[0, 1, 2, 3, 5], prog := mBimod_prog_37 }
private def mBimod_prog_38 : K3Prog :=
  let p0 := SingleRuleK3.K3Prog.seedK3 0 1 3
  let p1 := spokeGadgetFlex p0 0 1 0 2 1000
  p1

private def mBimod_38 : MarkedBimodK3Spec :=
  { atomIdx := 1, tau := false, eqT := [], eqB := [(0, 2)], eqI := [(0, 2)],
    nQ := 4, qMap := #[0, 1, 0, 2, 0, 3], repMap := #[0, 1, 3, 5], prog := mBimod_prog_38 }
private def mBimod_prog_39 : K3Prog :=
  let p0 := seedEdge 0 1 2000
  let p1 := spokeGadgetFlex p0 0 1 0 2 1000
  let p2 := spokeGadgetFlex p1 1 0 1 3 1001
  p2

private def mBimod_39 : MarkedBimodK3Spec :=
  { atomIdx := 1, tau := false, eqT := [], eqB := [(0, 2)], eqI := [(1, 2)],
    nQ := 4, qMap := #[0, 1, 1, 2, 1, 3], repMap := #[0, 1, 3, 5], prog := mBimod_prog_39 }
private def mBimod_prog_40 : K3Prog :=
  let p0 := SingleRuleK3.K3Prog.seedK3 0 1 3
  let p1 := spokeGadgetFlex p0 0 1 0 2 1000
  p1

private def mBimod_40 : MarkedBimodK3Spec :=
  { atomIdx := 1, tau := false, eqT := [], eqB := [(1, 1)], eqI := [(0, 1)],
    nQ := 4, qMap := #[0, 0, 1, 2, 3, 0], repMap := #[0, 2, 3, 4], prog := mBimod_prog_40 }
private def mBimod_prog_41 : K3Prog :=
  let p0 := seedEdge 0 1 2000
  let p1 := spokeGadgetFlex p0 0 1 0 2 1000
  let p2 := spokeGadgetFlex p1 0 1 0 3 1001
  p2

private def mBimod_41 : MarkedBimodK3Spec :=
  { atomIdx := 1, tau := false, eqT := [], eqB := [(1, 2)], eqI := [(0, 2)],
    nQ := 4, qMap := #[0, 1, 0, 2, 3, 0], repMap := #[0, 1, 3, 4], prog := mBimod_prog_41 }
private def mBimod_prog_42 : K3Prog :=
  let p0 := SingleRuleK3.K3Prog.seedK3 0 1 2
  let p1 := SingleRuleK3.K3Prog.glueK3 p0 1 2 4
  let p2 := SingleRuleK3.K3Prog.glueK3 p1 2 4 3
  p2

private def mBimod_42 : MarkedBimodK3Spec :=
  { atomIdx := 1, tau := false, eqT := [(0, 0)], eqB := [], eqI := [],
    nQ := 5, qMap := #[0, 1, 2, 0, 3, 4], repMap := #[0, 1, 2, 4, 5], prog := mBimod_prog_42 }
private def mBimod_prog_43 : K3Prog :=
  let p0 := SingleRuleK3.K3Prog.seedK3 0 1 3
  let p1 := SingleRuleK3.K3Prog.glueK3 p0 1 3 2
  p1

private def mBimod_43 : MarkedBimodK3Spec :=
  { atomIdx := 1, tau := false, eqT := [(0, 0)], eqB := [], eqI := [(0, 1)],
    nQ := 4, qMap := #[0, 0, 1, 0, 2, 3], repMap := #[0, 2, 4, 5], prog := mBimod_prog_43 }
private def mBimod_prog_44 : K3Prog :=
  let p0 := SingleRuleK3.K3Prog.seedK3 0 1 3
  let p1 := SingleRuleK3.K3Prog.glueK3 p0 0 3 2
  p1

private def mBimod_44 : MarkedBimodK3Spec :=
  { atomIdx := 1, tau := false, eqT := [(0, 0)], eqB := [], eqI := [(0, 2)],
    nQ := 4, qMap := #[0, 1, 0, 0, 2, 3], repMap := #[0, 1, 4, 5], prog := mBimod_prog_44 }
private def mBimod_prog_45 : K3Prog :=
  let p0 := SingleRuleK3.K3Prog.seedK3 0 1 2
  let p1 := SingleRuleK3.K3Prog.glueK3 p0 1 2 3
  let p2 := spokeGadgetFlex p1 0 1 0 4 1000
  p2

private def mBimod_45 : MarkedBimodK3Spec :=
  { atomIdx := 1, tau := true, eqT := [], eqB := [], eqI := [(0, 1)],
    nQ := 5, qMap := #[0, 0, 1, 2, 3, 4], repMap := #[0, 2, 3, 4, 5], prog := mBimod_prog_45 }
private def mBimod_prog_46 : K3Prog :=
  let p0 := SingleRuleK3.K3Prog.seedK3 0 1 2
  let p1 := SingleRuleK3.K3Prog.glueK3 p0 0 2 3
  let p2 := spokeGadgetFlex p1 0 1 0 4 1000
  p2

private def mBimod_46 : MarkedBimodK3Spec :=
  { atomIdx := 1, tau := true, eqT := [], eqB := [], eqI := [(0, 2)],
    nQ := 5, qMap := #[0, 1, 0, 2, 3, 4], repMap := #[0, 1, 3, 4, 5], prog := mBimod_prog_46 }
private def mBimod_prog_47 : K3Prog :=
  let p0 := SingleRuleK3.K3Prog.seedK3 1 2 3
  let p1 := spokeGadgetFlex p0 1 2 1 0 1000
  let p2 := spokeGadgetFlex p1 0 1 0 4 1001
  p2

private def mBimod_47 : MarkedBimodK3Spec :=
  { atomIdx := 1, tau := true, eqT := [], eqB := [], eqI := [(1, 2)],
    nQ := 5, qMap := #[0, 1, 1, 2, 3, 4], repMap := #[0, 1, 3, 4, 5], prog := mBimod_prog_47 }
private def mBimod_prog_48 : K3Prog :=
  let p0 := SingleRuleK3.K3Prog.seedK3 0 1 2
  let p1 := SingleRuleK3.K3Prog.glueK3 p0 1 2 3
  let p2 := SingleRuleK3.K3Prog.glueK3 p1 2 3 4
  p2

private def mBimod_48 : MarkedBimodK3Spec :=
  { atomIdx := 1, tau := true, eqT := [], eqB := [(0, 0)], eqI := [],
    nQ := 5, qMap := #[0, 1, 2, 3, 4, 0], repMap := #[0, 1, 2, 3, 4], prog := mBimod_prog_48 }
private def mBimod_prog_49 : K3Prog :=
  let p0 := SingleRuleK3.K3Prog.seedK3 0 1 2
  let p1 := SingleRuleK3.K3Prog.glueK3 p0 1 2 3
  p1

private def mBimod_49 : MarkedBimodK3Spec :=
  { atomIdx := 1, tau := true, eqT := [], eqB := [(0, 0)], eqI := [(0, 1)],
    nQ := 4, qMap := #[0, 0, 1, 2, 3, 0], repMap := #[0, 2, 3, 4], prog := mBimod_prog_49 }
private def mBimod_prog_50 : K3Prog :=
  let p0 := SingleRuleK3.K3Prog.seedK3 0 1 2
  let p1 := SingleRuleK3.K3Prog.glueK3 p0 0 2 3
  p1

private def mBimod_50 : MarkedBimodK3Spec :=
  { atomIdx := 1, tau := true, eqT := [], eqB := [(0, 0)], eqI := [(0, 2)],
    nQ := 4, qMap := #[0, 1, 0, 2, 3, 0], repMap := #[0, 1, 3, 4], prog := mBimod_prog_50 }
private def mBimod_prog_51 : K3Prog :=
  let p0 := SingleRuleK3.K3Prog.seedK3 0 1 2
  let p1 := SingleRuleK3.K3Prog.glueK3 p0 1 2 3
  let p2 := spokeGadgetFlex p1 0 1 0 4 1000
  p2

private def mBimod_51 : MarkedBimodK3Spec :=
  { atomIdx := 1, tau := true, eqT := [(0, 1)], eqB := [], eqI := [],
    nQ := 5, qMap := #[0, 1, 2, 1, 3, 4], repMap := #[0, 1, 2, 4, 5], prog := mBimod_prog_51 }
private def mBimod_prog_52 : K3Prog :=
  let p0 := SingleRuleK3.K3Prog.seedK3 0 1 2
  let p1 := spokeGadgetFlex p0 0 1 0 3 1000
  p1

private def mBimod_52 : MarkedBimodK3Spec :=
  { atomIdx := 1, tau := true, eqT := [(0, 1)], eqB := [], eqI := [(0, 1)],
    nQ := 4, qMap := #[0, 0, 1, 0, 2, 3], repMap := #[0, 2, 4, 5], prog := mBimod_prog_52 }
private def mBimod_prog_53 : K3Prog :=
  let p0 := seedEdge 0 1 2000
  let p1 := spokeGadgetFlex p0 0 1 0 2 1000
  p1

private def mBimod_53 : MarkedBimodK3Spec :=
  { atomIdx := 1, tau := true, eqT := [(0, 1), (1, 2)], eqB := [], eqI := [(0, 1)],
    nQ := 3, qMap := #[0, 0, 1, 0, 1, 2], repMap := #[0, 2, 5], prog := mBimod_prog_53 }
private def mBimod_prog_54 : K3Prog :=
  let p0 := SingleRuleK3.K3Prog.seedK3 0 1 2
  let p1 := spokeGadgetFlex p0 0 1 0 4 1000
  let p2 := spokeGadgetFlex p1 2 0 2 3 1001
  p2

private def mBimod_54 : MarkedBimodK3Spec :=
  { atomIdx := 1, tau := true, eqT := [(0, 2)], eqB := [], eqI := [],
    nQ := 5, qMap := #[0, 1, 2, 2, 3, 4], repMap := #[0, 1, 2, 4, 5], prog := mBimod_prog_54 }
private def mBimod_prog_55 : K3Prog :=
  let p0 := seedEdge 0 1 2000
  let p1 := spokeGadgetFlex p0 0 1 0 3 1000
  let p2 := spokeGadgetFlex p1 1 0 1 2 1001
  p2

private def mBimod_55 : MarkedBimodK3Spec :=
  { atomIdx := 1, tau := true, eqT := [(0, 2)], eqB := [], eqI := [(0, 1)],
    nQ := 4, qMap := #[0, 0, 1, 1, 2, 3], repMap := #[0, 2, 4, 5], prog := mBimod_prog_55 }
private def mBimod_prog_56 : K3Prog :=
  let p0 := seedEdge 0 1 2000
  let p1 := spokeGadgetFlex p0 0 1 0 2 1000
  let p2 := spokeGadgetFlex p1 0 1 0 3 1001
  p2

private def mBimod_56 : MarkedBimodK3Spec :=
  { atomIdx := 1, tau := true, eqT := [(0, 2)], eqB := [], eqI := [(0, 2)],
    nQ := 4, qMap := #[0, 1, 0, 0, 2, 3], repMap := #[0, 1, 4, 5], prog := mBimod_prog_56 }
private def mBimod_prog_57 : K3Prog :=
  let p0 := SingleRuleK3.K3Prog.seedK3 0 1 2
  let p1 := SingleRuleK3.K3Prog.glueK3 p0 1 2 3
  let p2 := spokeGadgetFlex p1 0 1 0 4 1000
  p2

private def mBimod_57 : MarkedBimodK3Spec :=
  { atomIdx := 1, tau := true, eqT := [(1, 2)], eqB := [], eqI := [],
    nQ := 5, qMap := #[0, 1, 2, 3, 2, 4], repMap := #[0, 1, 2, 3, 5], prog := mBimod_prog_57 }
private def mBimod_prog_58 : K3Prog :=
  let p0 := SingleRuleK3.K3Prog.seedK3 0 1 2
  let p1 := spokeGadgetFlex p0 0 1 0 3 1000
  p1

private def mBimod_58 : MarkedBimodK3Spec :=
  { atomIdx := 1, tau := true, eqT := [(1, 2)], eqB := [], eqI := [(0, 1)],
    nQ := 4, qMap := #[0, 0, 1, 2, 1, 3], repMap := #[0, 2, 3, 5], prog := mBimod_prog_58 }
private def mBimod_prog_59 : K3Prog :=
  let p0 := SingleRuleK3.K3Prog.seedK3 0 1 2
  let p1 := spokeGadgetFlex p0 0 1 0 3 1000
  p1

private def mBimod_59 : MarkedBimodK3Spec :=
  { atomIdx := 1, tau := true, eqT := [(1, 2)], eqB := [], eqI := [(0, 2)],
    nQ := 4, qMap := #[0, 1, 0, 2, 0, 3], repMap := #[0, 1, 3, 5], prog := mBimod_prog_59 }
private def mBimod_prog_60 : K3Prog :=
  let p0 := SingleRuleK3.K3Prog.seedK3 0 1 3
  let p1 := spokeGadgetFlex p0 0 1 0 2 1000
  p1

private def mBimod_60 : MarkedBimodK3Spec :=
  { atomIdx := 2, tau := false, eqT := [], eqB := [], eqI := [(0, 1)],
    nQ := 4, qMap := #[0, 0, 1, 2, 3], repMap := #[0, 2, 3, 4], prog := mBimod_prog_60 }
private def mBimod_prog_61 : K3Prog :=
  let p0 := SingleRuleK3.K3Prog.seedK3 0 1 3
  let p1 := spokeGadgetFlex p0 0 1 0 2 1000
  p1

private def mBimod_61 : MarkedBimodK3Spec :=
  { atomIdx := 2, tau := false, eqT := [], eqB := [], eqI := [(0, 2)],
    nQ := 4, qMap := #[0, 1, 0, 2, 3], repMap := #[0, 1, 3, 4], prog := mBimod_prog_61 }
private def mBimod_prog_62 : K3Prog :=
  let p0 := seedEdge 0 1 2000
  let p1 := spokeGadgetFlex p0 0 1 0 2 1000
  let p2 := spokeGadgetFlex p1 1 0 1 3 1001
  p2

private def mBimod_62 : MarkedBimodK3Spec :=
  { atomIdx := 2, tau := false, eqT := [], eqB := [], eqI := [(1, 2)],
    nQ := 4, qMap := #[0, 1, 1, 2, 3], repMap := #[0, 1, 3, 4], prog := mBimod_prog_62 }
private def mBimod_prog_63 : K3Prog :=
  let p0 := seedEdge 0 1 2000
  let p1 := spokeGadgetFlex p0 0 1 0 2 1000
  p1

private def mBimod_63 : MarkedBimodK3Spec :=
  { atomIdx := 2, tau := false, eqT := [], eqB := [(0, 1)], eqI := [(0, 1)],
    nQ := 3, qMap := #[0, 0, 1, 2, 0], repMap := #[0, 2, 3], prog := mBimod_prog_63 }
private def mBimod_prog_64 : K3Prog :=
  let p0 := SingleRuleK3.K3Prog.seedK3 0 1 2
  let p1 := spokeGadgetFlex p0 0 1 0 3 1000
  p1

private def mBimod_64 : MarkedBimodK3Spec :=
  { atomIdx := 2, tau := false, eqT := [], eqB := [(0, 2)], eqI := [],
    nQ := 4, qMap := #[0, 1, 2, 3, 2], repMap := #[0, 1, 2, 3], prog := mBimod_prog_64 }
private def mBimod_prog_65 : K3Prog :=
  let p0 := seedEdge 0 1 2000
  let p1 := spokeGadgetFlex p0 0 1 0 2 1000
  p1

private def mBimod_65 : MarkedBimodK3Spec :=
  { atomIdx := 2, tau := false, eqT := [], eqB := [(0, 2)], eqI := [(0, 1)],
    nQ := 3, qMap := #[0, 0, 1, 2, 1], repMap := #[0, 2, 3], prog := mBimod_prog_65 }
private def mBimod_prog_66 : K3Prog :=
  let p0 := seedEdge 0 1 2000
  let p1 := spokeGadgetFlex p0 0 1 0 2 1000
  p1

private def mBimod_66 : MarkedBimodK3Spec :=
  { atomIdx := 2, tau := false, eqT := [], eqB := [(0, 2)], eqI := [(0, 2)],
    nQ := 3, qMap := #[0, 1, 0, 2, 0], repMap := #[0, 1, 3], prog := mBimod_prog_66 }
private def mBimod_prog_67 : K3Prog :=
  let p0 := SingleRuleK3.K3Prog.seedK3 0 1 2
  let p1 := SingleRuleK3.K3Prog.glueK3 p0 1 2 3
  p1

private def mBimod_67 : MarkedBimodK3Spec :=
  { atomIdx := 2, tau := false, eqT := [(0, 0)], eqB := [], eqI := [],
    nQ := 4, qMap := #[0, 1, 2, 0, 3], repMap := #[0, 1, 2, 4], prog := mBimod_prog_67 }
private def mBimod_prog_68 : K3Prog :=
  let p0 := SingleRuleK3.K3Prog.seedK3 0 1 2
  p0

private def mBimod_68 : MarkedBimodK3Spec :=
  { atomIdx := 2, tau := false, eqT := [(0, 0)], eqB := [], eqI := [(0, 1)],
    nQ := 3, qMap := #[0, 0, 1, 0, 2], repMap := #[0, 2, 4], prog := mBimod_prog_68 }
private def mBimod_prog_69 : K3Prog :=
  let p0 := SingleRuleK3.K3Prog.seedK3 0 1 2
  p0

private def mBimod_69 : MarkedBimodK3Spec :=
  { atomIdx := 2, tau := false, eqT := [(0, 0)], eqB := [], eqI := [(0, 2)],
    nQ := 3, qMap := #[0, 1, 0, 0, 2], repMap := #[0, 1, 4], prog := mBimod_prog_69 }
private def mBimod_prog_70 : K3Prog :=
  let p0 := SingleRuleK3.K3Prog.seedK3 0 1 2
  let p1 := spokeGadgetFlex p0 0 1 0 3 1000
  p1

private def mBimod_70 : MarkedBimodK3Spec :=
  { atomIdx := 2, tau := true, eqT := [], eqB := [], eqI := [(0, 1)],
    nQ := 4, qMap := #[0, 0, 1, 2, 3], repMap := #[0, 2, 3, 4], prog := mBimod_prog_70 }
private def mBimod_prog_71 : K3Prog :=
  let p0 := SingleRuleK3.K3Prog.seedK3 0 1 2
  let p1 := spokeGadgetFlex p0 0 1 0 3 1000
  p1

private def mBimod_71 : MarkedBimodK3Spec :=
  { atomIdx := 2, tau := true, eqT := [], eqB := [], eqI := [(0, 2)],
    nQ := 4, qMap := #[0, 1, 0, 2, 3], repMap := #[0, 1, 3, 4], prog := mBimod_prog_71 }
private def mBimod_prog_72 : K3Prog :=
  let p0 := seedEdge 0 1 2000
  let p1 := spokeGadgetFlex p0 0 1 0 3 1000
  let p2 := spokeGadgetFlex p1 1 0 1 2 1001
  p2

private def mBimod_72 : MarkedBimodK3Spec :=
  { atomIdx := 2, tau := true, eqT := [], eqB := [], eqI := [(1, 2)],
    nQ := 4, qMap := #[0, 1, 1, 2, 3], repMap := #[0, 1, 3, 4], prog := mBimod_prog_72 }
private def mBimod_prog_73 : K3Prog :=
  let p0 := seedEdge 0 1 2000
  let p1 := spokeGadgetFlex p0 0 1 0 2 1000
  p1

private def mBimod_73 : MarkedBimodK3Spec :=
  { atomIdx := 2, tau := true, eqT := [(0, 1)], eqB := [], eqI := [(0, 1)],
    nQ := 3, qMap := #[0, 0, 1, 0, 2], repMap := #[0, 2, 4], prog := mBimod_prog_73 }
private def mBimod_prog_74 : K3Prog :=
  let p0 := seedEdge 0 1 2000
  let p1 := spokeGadgetFlex p0 0 1 0 2 1000
  p1

private def mBimod_74 : MarkedBimodK3Spec :=
  { atomIdx := 2, tau := true, eqT := [(0, 2)], eqB := [], eqI := [(0, 1)],
    nQ := 3, qMap := #[0, 0, 1, 1, 2], repMap := #[0, 2, 4], prog := mBimod_prog_74 }
private def mBimod_prog_75 : K3Prog :=
  let p0 := SingleRuleK3.K3Prog.seedK3 0 1 2
  let p1 := SingleRuleK3.K3Prog.glueK3 p0 0 2 8
  let p2 := SingleRuleK3.K3Prog.glueK3 p1 1 2 6
  let p3 := SingleRuleK3.K3Prog.glueK3 p2 1 6 5
  let p4 := SingleRuleK3.K3Prog.glueK3 p3 1 5 4
  let p5 := SingleRuleK3.K3Prog.glueK3 p4 2 6 7
  let p6 := SingleRuleK3.K3Prog.glueK3 p5 2 7 8
  let p7 := spokeGadgetFlex p6 0 1 0 3 1000
  let p8 := SingleRuleK3.K3Prog.forgetVertex p7 2
  p8

private def mBimod_75 : MarkedBimodK3Spec :=
  { atomIdx := 3, tau := false, eqT := [], eqB := [], eqI := [(0, 1)],
    nQ := 9, qMap := #[0, 0, 1, 2, 3, 4, 5, 6, 7, 8], repMap := #[0, 2, 3, 4, 5, 6, 7, 8, 9], prog := mBimod_prog_75 }
private def mBimod_prog_76 : K3Prog :=
  let p0 := SingleRuleK3.K3Prog.seedK3 0 1 5
  let p1 := SingleRuleK3.K3Prog.glueK3 p0 0 5 6
  let p2 := SingleRuleK3.K3Prog.glueK3 p1 0 6 7
  let p3 := SingleRuleK3.K3Prog.glueK3 p2 1 5 4
  let p4 := SingleRuleK3.K3Prog.glueK3 p3 1 4 3
  let p5 := spokeGadgetFlex p4 0 1 0 2 1000
  p5

private def mBimod_76 : MarkedBimodK3Spec :=
  { atomIdx := 3, tau := false, eqT := [], eqB := [], eqI := [(0, 1), (1, 3)],
    nQ := 8, qMap := #[0, 0, 1, 0, 2, 3, 4, 5, 6, 7], repMap := #[0, 2, 4, 5, 6, 7, 8, 9], prog := mBimod_prog_76 }
private def mBimod_prog_77 : K3Prog :=
  let p0 := SingleRuleK3.K3Prog.seedK3 0 1 2
  let p1 := SingleRuleK3.K3Prog.glueK3 p0 0 2 6
  let p2 := SingleRuleK3.K3Prog.glueK3 p1 0 6 5
  let p3 := SingleRuleK3.K3Prog.glueK3 p2 0 5 4
  let p4 := SingleRuleK3.K3Prog.glueK3 p3 1 2 8
  let p5 := SingleRuleK3.K3Prog.glueK3 p4 2 6 7
  let p6 := SingleRuleK3.K3Prog.glueK3 p5 2 7 8
  let p7 := spokeGadgetFlex p6 0 1 0 3 1000
  let p8 := SingleRuleK3.K3Prog.forgetVertex p7 2
  p8

private def mBimod_77 : MarkedBimodK3Spec :=
  { atomIdx := 3, tau := false, eqT := [], eqB := [], eqI := [(0, 2)],
    nQ := 9, qMap := #[0, 1, 0, 2, 3, 4, 5, 6, 7, 8], repMap := #[0, 1, 3, 4, 5, 6, 7, 8, 9], prog := mBimod_prog_77 }
private def mBimod_prog_78 : K3Prog :=
  let p0 := SingleRuleK3.K3Prog.seedK3 1 2 6
  let p1 := SingleRuleK3.K3Prog.glueK3 p0 1 2 8
  let p2 := SingleRuleK3.K3Prog.glueK3 p1 1 6 5
  let p3 := SingleRuleK3.K3Prog.glueK3 p2 1 5 4
  let p4 := SingleRuleK3.K3Prog.glueK3 p3 2 6 7
  let p5 := SingleRuleK3.K3Prog.glueK3 p4 2 7 8
  let p6 := spokeGadgetFlex p5 1 2 1 0 1000
  let p7 := spokeGadgetFlex p6 0 1 0 3 1001
  let p8 := SingleRuleK3.K3Prog.forgetVertex p7 2
  p8

private def mBimod_78 : MarkedBimodK3Spec :=
  { atomIdx := 3, tau := false, eqT := [], eqB := [], eqI := [(1, 2)],
    nQ := 9, qMap := #[0, 1, 1, 2, 3, 4, 5, 6, 7, 8], repMap := #[0, 1, 3, 4, 5, 6, 7, 8, 9], prog := mBimod_prog_78 }
private def mBimod_prog_79 : K3Prog :=
  let p0 := SingleRuleK3.K3Prog.seedK3 0 1 2
  let p1 := SingleRuleK3.K3Prog.glueK3 p0 1 2 6
  let p2 := SingleRuleK3.K3Prog.glueK3 p1 1 6 7
  let p3 := SingleRuleK3.K3Prog.glueK3 p2 1 7 8
  let p4 := SingleRuleK3.K3Prog.glueK3 p3 2 6 5
  let p5 := SingleRuleK3.K3Prog.glueK3 p4 2 5 4
  let p6 := spokeGadgetFlex p5 0 1 0 3 1000
  p6

private def mBimod_79 : MarkedBimodK3Spec :=
  { atomIdx := 3, tau := false, eqT := [], eqB := [], eqI := [(1, 3)],
    nQ := 9, qMap := #[0, 1, 2, 1, 3, 4, 5, 6, 7, 8], repMap := #[0, 1, 2, 4, 5, 6, 7, 8, 9], prog := mBimod_prog_79 }
private def mBimod_prog_80 : K3Prog :=
  let p0 := SingleRuleK3.K3Prog.seedK3 0 1 2
  let p1 := SingleRuleK3.K3Prog.glueK3 p0 1 2 8
  let p2 := SingleRuleK3.K3Prog.glueK3 p1 2 8 7
  let p3 := SingleRuleK3.K3Prog.glueK3 p2 2 7 6
  let p4 := SingleRuleK3.K3Prog.glueK3 p3 2 6 5
  let p5 := SingleRuleK3.K3Prog.glueK3 p4 2 5 4
  let p6 := spokeGadgetFlex p5 0 1 0 3 1000
  p6

private def mBimod_80 : MarkedBimodK3Spec :=
  { atomIdx := 3, tau := false, eqT := [], eqB := [], eqI := [(2, 3)],
    nQ := 9, qMap := #[0, 1, 2, 2, 3, 4, 5, 6, 7, 8], repMap := #[0, 1, 2, 4, 5, 6, 7, 8, 9], prog := mBimod_prog_80 }
private def mBimod_prog_81 : K3Prog :=
  let p0 := SingleRuleK3.K3Prog.seedK3 1 2 5
  let p1 := SingleRuleK3.K3Prog.glueK3 p0 1 2 7
  let p2 := SingleRuleK3.K3Prog.glueK3 p1 1 5 4
  let p3 := SingleRuleK3.K3Prog.glueK3 p2 2 5 6
  let p4 := SingleRuleK3.K3Prog.glueK3 p3 2 6 7
  let p5 := spokeGadgetFlex p4 1 2 1 0 1000
  let p6 := spokeGadgetFlex p5 0 1 0 3 1001
  let p7 := SingleRuleK3.K3Prog.forgetVertex p6 2
  p7

private def mBimod_81 : MarkedBimodK3Spec :=
  { atomIdx := 3, tau := false, eqT := [], eqB := [(0, 2)], eqI := [(1, 2)],
    nQ := 8, qMap := #[0, 1, 1, 2, 3, 1, 4, 5, 6, 7], repMap := #[0, 1, 3, 4, 6, 7, 8, 9], prog := mBimod_prog_81 }
private def mBimod_prog_82 : K3Prog :=
  let p0 := SingleRuleK3.K3Prog.seedK3 0 1 2
  let p1 := SingleRuleK3.K3Prog.glueK3 p0 0 2 5
  let p2 := SingleRuleK3.K3Prog.glueK3 p1 1 2 6
  let p3 := SingleRuleK3.K3Prog.glueK3 p2 2 5 6
  let p4 := spokeGadgetFlex p3 0 1 0 3 1000
  let p5 := spokeGadgetFlex p4 0 1 0 4 1001
  let p6 := SingleRuleK3.K3Prog.forgetVertex p5 2
  p6

private def mBimod_82 : MarkedBimodK3Spec :=
  { atomIdx := 3, tau := false, eqT := [], eqB := [(0, 2), (2, 2)], eqI := [(0, 2)],
    nQ := 7, qMap := #[0, 1, 0, 2, 3, 0, 4, 0, 5, 6], repMap := #[0, 1, 3, 4, 6, 8, 9], prog := mBimod_prog_82 }
private def mBimod_prog_83 : K3Prog :=
  let p0 := SingleRuleK3.K3Prog.seedK3 0 1 2
  let p1 := SingleRuleK3.K3Prog.glueK3 p0 0 2 5
  let p2 := SingleRuleK3.K3Prog.glueK3 p1 1 2 7
  let p3 := SingleRuleK3.K3Prog.glueK3 p2 2 5 6
  let p4 := SingleRuleK3.K3Prog.glueK3 p3 2 6 7
  let p5 := spokeGadgetFlex p4 0 1 0 3 1000
  let p6 := spokeGadgetFlex p5 0 1 0 4 1001
  let p7 := SingleRuleK3.K3Prog.forgetVertex p6 2
  p7

private def mBimod_83 : MarkedBimodK3Spec :=
  { atomIdx := 3, tau := false, eqT := [], eqB := [(1, 2)], eqI := [(0, 2)],
    nQ := 8, qMap := #[0, 1, 0, 2, 3, 4, 0, 5, 6, 7], repMap := #[0, 1, 3, 4, 5, 7, 8, 9], prog := mBimod_prog_83 }
private def mBimod_prog_84 : K3Prog :=
  let p0 := SingleRuleK3.K3Prog.seedK3 1 2 5
  let p1 := spokeGadgetFlex p0 1 2 1 0 1000
  let p2 := spokeGadgetFlex p1 0 1 0 3 1001
  let p3 := spokeGadgetFlex p2 1 0 1 4 1002
  let p4 := SingleRuleK3.K3Prog.forgetVertex p3 2
  p4

private def mBimod_84 : MarkedBimodK3Spec :=
  { atomIdx := 3, tau := false, eqT := [], eqB := [(4, 1), (0, 2), (2, 2)], eqI := [(1, 2)],
    nQ := 6, qMap := #[0, 1, 1, 2, 3, 1, 4, 1, 5, 1], repMap := #[0, 1, 3, 4, 6, 8], prog := mBimod_prog_84 }
private def mBimod_prog_85 : K3Prog :=
  let p0 := SingleRuleK3.K3Prog.seedK3 0 1 2
  let p1 := SingleRuleK3.K3Prog.glueK3 p0 0 2 4
  let p2 := SingleRuleK3.K3Prog.glueK3 p1 0 4 3
  let p3 := SingleRuleK3.K3Prog.glueK3 p2 1 2 6
  let p4 := SingleRuleK3.K3Prog.glueK3 p3 2 4 5
  let p5 := SingleRuleK3.K3Prog.glueK3 p4 2 5 6
  let p6 := SingleRuleK3.K3Prog.forgetVertex p5 2
  p6

private def mBimod_85 : MarkedBimodK3Spec :=
  { atomIdx := 3, tau := false, eqT := [(0, 0)], eqB := [(0, 2)], eqI := [(0, 2)],
    nQ := 7, qMap := #[0, 1, 0, 2, 0, 0, 3, 4, 5, 6], repMap := #[0, 1, 3, 6, 7, 8, 9], prog := mBimod_prog_85 }
private def mBimod_prog_86 : K3Prog :=
  let p0 := SingleRuleK3.K3Prog.seedK3 0 1 2
  let p1 := SingleRuleK3.K3Prog.glueK3 p0 0 2 4
  let p2 := SingleRuleK3.K3Prog.glueK3 p1 1 2 5
  let p3 := SingleRuleK3.K3Prog.glueK3 p2 2 4 5
  let p4 := spokeGadgetFlex p3 0 1 0 3 1000
  let p5 := SingleRuleK3.K3Prog.forgetVertex p4 2
  p5

private def mBimod_86 : MarkedBimodK3Spec :=
  { atomIdx := 3, tau := false, eqT := [(0, 0)], eqB := [(0, 2), (2, 2)], eqI := [(0, 2)],
    nQ := 6, qMap := #[0, 1, 0, 2, 0, 0, 3, 0, 4, 5], repMap := #[0, 1, 3, 6, 8, 9], prog := mBimod_prog_86 }
private def mBimod_prog_87 : K3Prog :=
  let p0 := SingleRuleK3.K3Prog.seedK3 0 1 2
  let p1 := SingleRuleK3.K3Prog.glueK3 p0 0 2 3
  let p2 := SingleRuleK3.K3Prog.glueK3 p1 1 2 5
  let p3 := SingleRuleK3.K3Prog.glueK3 p2 1 5 6
  let p4 := SingleRuleK3.K3Prog.glueK3 p3 1 6 7
  let p5 := SingleRuleK3.K3Prog.glueK3 p4 2 3 4
  let p6 := SingleRuleK3.K3Prog.glueK3 p5 2 4 5
  let p7 := spokeGadgetFlex p6 0 1 0 8 1000
  let p8 := SingleRuleK3.K3Prog.forgetVertex p7 2
  p8

private def mBimod_87 : MarkedBimodK3Spec :=
  { atomIdx := 3, tau := true, eqT := [], eqB := [], eqI := [(0, 1)],
    nQ := 9, qMap := #[0, 0, 1, 2, 3, 4, 5, 6, 7, 8], repMap := #[0, 2, 3, 4, 5, 6, 7, 8, 9], prog := mBimod_prog_87 }
private def mBimod_prog_88 : K3Prog :=
  let p0 := SingleRuleK3.K3Prog.seedK3 0 1 2
  let p1 := SingleRuleK3.K3Prog.glueK3 p0 0 2 5
  let p2 := SingleRuleK3.K3Prog.glueK3 p1 0 5 6
  let p3 := SingleRuleK3.K3Prog.glueK3 p2 0 6 7
  let p4 := SingleRuleK3.K3Prog.glueK3 p3 1 2 3
  let p5 := SingleRuleK3.K3Prog.glueK3 p4 2 3 4
  let p6 := SingleRuleK3.K3Prog.glueK3 p5 2 4 5
  let p7 := spokeGadgetFlex p6 0 1 0 8 1000
  let p8 := SingleRuleK3.K3Prog.forgetVertex p7 2
  p8

private def mBimod_88 : MarkedBimodK3Spec :=
  { atomIdx := 3, tau := true, eqT := [], eqB := [], eqI := [(0, 2)],
    nQ := 9, qMap := #[0, 1, 0, 2, 3, 4, 5, 6, 7, 8], repMap := #[0, 1, 3, 4, 5, 6, 7, 8, 9], prog := mBimod_prog_88 }
private def mBimod_prog_89 : K3Prog :=
  let p0 := SingleRuleK3.K3Prog.seedK3 1 2 3
  let p1 := SingleRuleK3.K3Prog.glueK3 p0 1 2 5
  let p2 := SingleRuleK3.K3Prog.glueK3 p1 1 5 6
  let p3 := SingleRuleK3.K3Prog.glueK3 p2 1 6 7
  let p4 := SingleRuleK3.K3Prog.glueK3 p3 2 3 4
  let p5 := SingleRuleK3.K3Prog.glueK3 p4 2 4 5
  let p6 := spokeGadgetFlex p5 1 2 1 0 1000
  let p7 := spokeGadgetFlex p6 0 1 0 8 1001
  let p8 := SingleRuleK3.K3Prog.forgetVertex p7 2
  p8

private def mBimod_89 : MarkedBimodK3Spec :=
  { atomIdx := 3, tau := true, eqT := [], eqB := [], eqI := [(1, 2)],
    nQ := 9, qMap := #[0, 1, 1, 2, 3, 4, 5, 6, 7, 8], repMap := #[0, 1, 3, 4, 5, 6, 7, 8, 9], prog := mBimod_prog_89 }
private def mBimod_prog_90 : K3Prog :=
  let p0 := SingleRuleK3.K3Prog.seedK3 0 1 2
  let p1 := SingleRuleK3.K3Prog.glueK3 p0 1 2 3
  let p2 := SingleRuleK3.K3Prog.glueK3 p1 2 3 4
  let p3 := SingleRuleK3.K3Prog.glueK3 p2 2 4 5
  let p4 := SingleRuleK3.K3Prog.glueK3 p3 2 5 6
  let p5 := SingleRuleK3.K3Prog.glueK3 p4 2 6 7
  let p6 := spokeGadgetFlex p5 0 1 0 8 1000
  p6

private def mBimod_90 : MarkedBimodK3Spec :=
  { atomIdx := 3, tau := true, eqT := [], eqB := [], eqI := [(2, 3)],
    nQ := 9, qMap := #[0, 1, 2, 2, 3, 4, 5, 6, 7, 8], repMap := #[0, 1, 2, 4, 5, 6, 7, 8, 9], prog := mBimod_prog_90 }
private def mBimod_prog_91 : K3Prog :=
  let p0 := SingleRuleK3.K3Prog.seedK3 0 1 2
  let p1 := SingleRuleK3.K3Prog.glueK3 p0 0 2 3
  let p2 := SingleRuleK3.K3Prog.glueK3 p1 1 2 5
  let p3 := SingleRuleK3.K3Prog.glueK3 p2 1 5 6
  let p4 := SingleRuleK3.K3Prog.glueK3 p3 1 6 7
  let p5 := SingleRuleK3.K3Prog.glueK3 p4 2 3 4
  let p6 := SingleRuleK3.K3Prog.glueK3 p5 2 4 5
  let p7 := SingleRuleK3.K3Prog.forgetVertex p6 2
  p7

private def mBimod_91 : MarkedBimodK3Spec :=
  { atomIdx := 3, tau := true, eqT := [], eqB := [(0, 0)], eqI := [(0, 1)],
    nQ := 8, qMap := #[0, 0, 1, 2, 3, 4, 5, 6, 7, 0], repMap := #[0, 2, 3, 4, 5, 6, 7, 8], prog := mBimod_prog_91 }
private def mBimod_prog_92 : K3Prog :=
  let p0 := SingleRuleK3.K3Prog.seedK3 1 2 3
  let p1 := spokeGadgetFlex p0 1 2 1 0 1000
  let p2 := spokeGadgetFlex p1 0 1 0 5 1001
  let p3 := spokeGadgetFlex p2 1 0 1 4 1002
  let p4 := SingleRuleK3.K3Prog.forgetVertex p3 2
  p4

private def mBimod_92 : MarkedBimodK3Spec :=
  { atomIdx := 3, tau := true, eqT := [(0, 1), (2, 2), (4, 2)], eqB := [], eqI := [(1, 2)],
    nQ := 6, qMap := #[0, 1, 1, 2, 1, 3, 1, 4, 1, 5], repMap := #[0, 1, 3, 5, 7, 9], prog := mBimod_prog_92 }
private def mBimod_prog_93 : K3Prog :=
  let p0 := SingleRuleK3.K3Prog.seedK3 0 1 2
  let p1 := SingleRuleK3.K3Prog.glueK3 p0 0 2 3
  let p2 := SingleRuleK3.K3Prog.glueK3 p1 0 3 4
  let p3 := spokeGadgetFlex p2 0 1 0 5 1000
  let p4 := spokeGadgetFlex p3 0 1 0 6 1001
  p4

private def mBimod_93 : MarkedBimodK3Spec :=
  { atomIdx := 3, tau := true, eqT := [(3, 2)], eqB := [], eqI := [(0, 2), (2, 3)],
    nQ := 7, qMap := #[0, 1, 0, 0, 2, 3, 4, 0, 5, 6], repMap := #[0, 1, 4, 5, 6, 8, 9], prog := mBimod_prog_93 }
private def mBimod_prog_94 : K3Prog :=
  let p0 := SingleRuleK3.K3Prog.seedK3 0 1 2
  let p1 := SingleRuleK3.K3Prog.glueK3 p0 0 2 6
  let p2 := SingleRuleK3.K3Prog.glueK3 p1 1 2 4
  let p3 := SingleRuleK3.K3Prog.glueK3 p2 2 4 5
  let p4 := SingleRuleK3.K3Prog.glueK3 p3 2 5 6
  let p5 := spokeGadgetFlex p4 0 1 0 3 1000
  let p6 := SingleRuleK3.K3Prog.forgetVertex p5 2
  p6

private def mBimod_94 : MarkedBimodK3Spec :=
  { atomIdx := 4, tau := false, eqT := [], eqB := [], eqI := [(0, 1)],
    nQ := 7, qMap := #[0, 0, 1, 2, 3, 4, 5, 6], repMap := #[0, 2, 3, 4, 5, 6, 7], prog := mBimod_prog_94 }
private def mBimod_prog_95 : K3Prog :=
  let p0 := SingleRuleK3.K3Prog.seedK3 0 1 2
  let p1 := SingleRuleK3.K3Prog.glueK3 p0 0 2 4
  let p2 := SingleRuleK3.K3Prog.glueK3 p1 1 2 6
  let p3 := SingleRuleK3.K3Prog.glueK3 p2 2 4 5
  let p4 := SingleRuleK3.K3Prog.glueK3 p3 2 5 6
  let p5 := spokeGadgetFlex p4 0 1 0 3 1000
  let p6 := SingleRuleK3.K3Prog.forgetVertex p5 2
  p6

private def mBimod_95 : MarkedBimodK3Spec :=
  { atomIdx := 4, tau := false, eqT := [], eqB := [], eqI := [(0, 2)],
    nQ := 7, qMap := #[0, 1, 0, 2, 3, 4, 5, 6], repMap := #[0, 1, 3, 4, 5, 6, 7], prog := mBimod_prog_95 }
private def mBimod_prog_96 : K3Prog :=
  let p0 := SingleRuleK3.K3Prog.seedK3 0 1 2
  let p1 := SingleRuleK3.K3Prog.glueK3 p0 1 2 3
  let p2 := SingleRuleK3.K3Prog.glueK3 p1 1 3 6
  let p3 := SingleRuleK3.K3Prog.glueK3 p2 2 3 5
  let p4 := SingleRuleK3.K3Prog.glueK3 p3 3 5 6
  let p5 := spokeGadgetFlex p4 0 1 0 4 1000
  let p6 := SingleRuleK3.K3Prog.forgetVertex p5 3
  p6

private def mBimod_96 : MarkedBimodK3Spec :=
  { atomIdx := 4, tau := false, eqT := [], eqB := [(0, 2)], eqI := [],
    nQ := 7, qMap := #[0, 1, 2, 3, 4, 2, 5, 6], repMap := #[0, 1, 2, 3, 4, 6, 7], prog := mBimod_prog_96 }
private def mBimod_prog_97 : K3Prog :=
  let p0 := SingleRuleK3.K3Prog.seedK3 0 1 2
  let p1 := SingleRuleK3.K3Prog.glueK3 p0 0 2 3
  let p2 := SingleRuleK3.K3Prog.glueK3 p1 1 2 5
  let p3 := SingleRuleK3.K3Prog.glueK3 p2 2 3 4
  let p4 := SingleRuleK3.K3Prog.glueK3 p3 2 4 5
  let p5 := SingleRuleK3.K3Prog.forgetVertex p4 2
  p5

private def mBimod_97 : MarkedBimodK3Spec :=
  { atomIdx := 4, tau := false, eqT := [(0, 0)], eqB := [], eqI := [(0, 2)],
    nQ := 6, qMap := #[0, 1, 0, 2, 0, 3, 4, 5], repMap := #[0, 1, 3, 5, 6, 7], prog := mBimod_prog_97 }
private def mBimod_prog_98 : K3Prog :=
  let p0 := SingleRuleK3.K3Prog.seedK3 0 1 2
  let p1 := SingleRuleK3.K3Prog.glueK3 p0 0 2 5
  let p2 := SingleRuleK3.K3Prog.glueK3 p1 1 2 3
  let p3 := SingleRuleK3.K3Prog.glueK3 p2 2 3 4
  let p4 := SingleRuleK3.K3Prog.glueK3 p3 2 4 5
  let p5 := spokeGadgetFlex p4 0 1 0 6 1000
  let p6 := SingleRuleK3.K3Prog.forgetVertex p5 2
  p6

private def mBimod_98 : MarkedBimodK3Spec :=
  { atomIdx := 4, tau := true, eqT := [], eqB := [], eqI := [(0, 2)],
    nQ := 7, qMap := #[0, 1, 0, 2, 3, 4, 5, 6], repMap := #[0, 1, 3, 4, 5, 6, 7], prog := mBimod_prog_98 }
private def mBimod_prog_99 : K3Prog :=
  let p0 := SingleRuleK3.K3Prog.seedK3 0 1 4
  let p1 := SingleRuleK3.K3Prog.glueK3 p0 1 4 2
  let p2 := SingleRuleK3.K3Prog.glueK3 p1 1 2 3
  let p3 := SingleRuleK3.K3Prog.glueK3 p2 1 3 8
  let p4 := SingleRuleK3.K3Prog.glueK3 p3 2 4 5
  let p5 := SingleRuleK3.K3Prog.glueK3 p4 3 8 7
  let p6 := SingleRuleK3.K3Prog.glueK3 p5 3 7 6
  p6

private def mBimod_99 : MarkedBimodK3Spec :=
  { atomIdx := 5, tau := false, eqT := [], eqB := [], eqI := [(1, 4)],
    nQ := 9, qMap := #[0, 1, 2, 3, 1, 4, 5, 6, 7, 8], repMap := #[0, 1, 2, 3, 5, 6, 7, 8, 9], prog := mBimod_prog_99 }
private def mBimod_prog_100 : K3Prog :=
  let p0 := SingleRuleK3.K3Prog.seedK3 0 1 4
  let p1 := SingleRuleK3.K3Prog.glueK3 p0 0 4 2
  let p2 := SingleRuleK3.K3Prog.glueK3 p1 0 2 5
  let p3 := SingleRuleK3.K3Prog.glueK3 p2 1 4 3
  let p4 := SingleRuleK3.K3Prog.glueK3 p3 1 3 7
  let p5 := SingleRuleK3.K3Prog.glueK3 p4 2 3 4
  let p6 := SingleRuleK3.K3Prog.glueK3 p5 3 7 6
  let p7 := SingleRuleK3.K3Prog.forgetVertex p6 4
  p7

private def mBimod_100 : MarkedBimodK3Spec :=
  { atomIdx := 5, tau := false, eqT := [(0, 0)], eqB := [(2, 1)], eqI := [],
    nQ := 8, qMap := #[0, 1, 2, 3, 4, 0, 5, 6, 7, 1], repMap := #[0, 1, 2, 3, 4, 6, 7, 8], prog := mBimod_prog_100 }
private def mBimod_prog_101 : K3Prog :=
  let p0 := SingleRuleK3.K3Prog.seedK3 0 1 4
  let p1 := SingleRuleK3.K3Prog.glueK3 p0 0 4 2
  let p2 := SingleRuleK3.K3Prog.glueK3 p1 0 2 7
  let p3 := SingleRuleK3.K3Prog.glueK3 p2 1 4 3
  let p4 := SingleRuleK3.K3Prog.glueK3 p3 1 3 5
  let p5 := SingleRuleK3.K3Prog.glueK3 p4 2 3 4
  let p6 := SingleRuleK3.K3Prog.glueK3 p5 3 5 6
  let p7 := SingleRuleK3.K3Prog.forgetVertex p6 4
  p7

private def mBimod_101 : MarkedBimodK3Spec :=
  { atomIdx := 5, tau := true, eqT := [(0, 1)], eqB := [(1, 0)], eqI := [],
    nQ := 8, qMap := #[0, 1, 2, 3, 4, 1, 5, 6, 7, 0], repMap := #[0, 1, 2, 3, 4, 6, 7, 8], prog := mBimod_prog_101 }
private def mBimod_prog_102 : K3Prog :=
  let p0 := SingleRuleK3.K3Prog.seedK3 0 1 2
  let p1 := SingleRuleK3.K3Prog.glueK3 p0 1 2 4
  let p2 := SingleRuleK3.K3Prog.glueK3 p1 1 4 3
  let p3 := SingleRuleK3.K3Prog.glueK3 p2 1 3 11
  let p4 := SingleRuleK3.K3Prog.glueK3 p3 2 4 8
  let p5 := SingleRuleK3.K3Prog.glueK3 p4 2 8 7
  let p6 := SingleRuleK3.K3Prog.glueK3 p5 2 7 6
  let p7 := SingleRuleK3.K3Prog.glueK3 p6 3 4 10
  let p8 := SingleRuleK3.K3Prog.glueK3 p7 3 10 11
  let p9 := SingleRuleK3.K3Prog.glueK3 p8 4 8 9
  let p10 := SingleRuleK3.K3Prog.glueK3 p9 4 9 10
  let p11 := spokeGadgetFlex p10 0 1 0 5 1000
  let p12 := SingleRuleK3.K3Prog.forgetVertex p11 3
  let p13 := SingleRuleK3.K3Prog.forgetVertex p12 4
  p13

private def mBimod_102 : MarkedBimodK3Spec :=
  { atomIdx := 6, tau := false, eqT := [], eqB := [], eqI := [(1, 3)],
    nQ := 12, qMap := #[0, 1, 2, 1, 3, 4, 5, 6, 7, 8, 9, 10, 11], repMap := #[0, 1, 2, 4, 5, 6, 7, 8, 9, 10, 11, 12], prog := mBimod_prog_102 }
private def mBimod_prog_103 : K3Prog :=
  let p0 := SingleRuleK3.K3Prog.seedK3 0 1 3
  let p1 := SingleRuleK3.K3Prog.glueK3 p0 0 3 4
  let p2 := SingleRuleK3.K3Prog.glueK3 p1 0 4 2
  let p3 := SingleRuleK3.K3Prog.glueK3 p2 1 3 5
  let p4 := SingleRuleK3.K3Prog.glueK3 p3 2 4 8
  let p5 := SingleRuleK3.K3Prog.glueK3 p4 2 8 9
  let p6 := SingleRuleK3.K3Prog.glueK3 p5 2 9 10
  let p7 := SingleRuleK3.K3Prog.glueK3 p6 3 4 6
  let p8 := SingleRuleK3.K3Prog.glueK3 p7 3 5 6
  let p9 := SingleRuleK3.K3Prog.glueK3 p8 4 6 7
  let p10 := SingleRuleK3.K3Prog.glueK3 p9 4 7 8
  let p11 := spokeGadgetFlex p10 0 1 0 11 1000
  let p12 := SingleRuleK3.K3Prog.forgetVertex p11 3
  let p13 := SingleRuleK3.K3Prog.forgetVertex p12 4
  p13

private def mBimod_103 : MarkedBimodK3Spec :=
  { atomIdx := 6, tau := true, eqT := [], eqB := [], eqI := [(0, 3)],
    nQ := 12, qMap := #[0, 1, 2, 0, 3, 4, 5, 6, 7, 8, 9, 10, 11], repMap := #[0, 1, 2, 4, 5, 6, 7, 8, 9, 10, 11, 12], prog := mBimod_prog_103 }
private def mBimod_prog_104 : K3Prog :=
  let p0 := SingleRuleK3.K3Prog.seedK3 0 1 2
  let p1 := SingleRuleK3.K3Prog.glueK3 p0 1 2 4
  let p2 := SingleRuleK3.K3Prog.glueK3 p1 1 4 3
  let p3 := SingleRuleK3.K3Prog.glueK3 p2 1 3 5
  let p4 := SingleRuleK3.K3Prog.glueK3 p3 2 4 8
  let p5 := SingleRuleK3.K3Prog.glueK3 p4 2 8 9
  let p6 := SingleRuleK3.K3Prog.glueK3 p5 2 9 10
  let p7 := SingleRuleK3.K3Prog.glueK3 p6 3 4 6
  let p8 := SingleRuleK3.K3Prog.glueK3 p7 3 5 6
  let p9 := SingleRuleK3.K3Prog.glueK3 p8 4 6 7
  let p10 := SingleRuleK3.K3Prog.glueK3 p9 4 7 8
  let p11 := spokeGadgetFlex p10 0 1 0 11 1000
  let p12 := SingleRuleK3.K3Prog.forgetVertex p11 3
  let p13 := SingleRuleK3.K3Prog.forgetVertex p12 4
  p13

private def mBimod_104 : MarkedBimodK3Spec :=
  { atomIdx := 6, tau := true, eqT := [], eqB := [], eqI := [(1, 3)],
    nQ := 12, qMap := #[0, 1, 2, 1, 3, 4, 5, 6, 7, 8, 9, 10, 11], repMap := #[0, 1, 2, 4, 5, 6, 7, 8, 9, 10, 11, 12], prog := mBimod_prog_104 }
private def mBimod_prog_105 : K3Prog :=
  let p0 := SingleRuleK3.K3Prog.seedK3 0 1 2
  let p1 := SingleRuleK3.K3Prog.glueK3 p0 1 2 3
  let p2 := SingleRuleK3.K3Prog.glueK3 p1 1 3 5
  let p3 := SingleRuleK3.K3Prog.glueK3 p2 2 3 4
  let p4 := SingleRuleK3.K3Prog.glueK3 p3 2 4 8
  let p5 := SingleRuleK3.K3Prog.glueK3 p4 2 8 9
  let p6 := SingleRuleK3.K3Prog.glueK3 p5 2 9 10
  let p7 := SingleRuleK3.K3Prog.glueK3 p6 3 4 6
  let p8 := SingleRuleK3.K3Prog.glueK3 p7 3 5 6
  let p9 := SingleRuleK3.K3Prog.glueK3 p8 4 6 7
  let p10 := SingleRuleK3.K3Prog.glueK3 p9 4 7 8
  let p11 := spokeGadgetFlex p10 0 1 0 11 1000
  let p12 := SingleRuleK3.K3Prog.forgetVertex p11 3
  let p13 := SingleRuleK3.K3Prog.forgetVertex p12 4
  p13

private def mBimod_105 : MarkedBimodK3Spec :=
  { atomIdx := 6, tau := true, eqT := [], eqB := [], eqI := [(2, 3)],
    nQ := 12, qMap := #[0, 1, 2, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11], repMap := #[0, 1, 2, 4, 5, 6, 7, 8, 9, 10, 11, 12], prog := mBimod_prog_105 }
private def mBimod_prog_106 : K3Prog :=
  let p0 := SingleRuleK3.K3Prog.seedK3 0 1 4
  let p1 := SingleRuleK3.K3Prog.glueK3 p0 0 4 5
  let p2 := SingleRuleK3.K3Prog.glueK3 p1 1 4 10
  let p3 := SingleRuleK3.K3Prog.glueK3 p2 4 10 3
  let p4 := SingleRuleK3.K3Prog.glueK3 p3 3 4 2
  let p5 := SingleRuleK3.K3Prog.glueK3 p4 2 4 7
  let p6 := SingleRuleK3.K3Prog.glueK3 p5 3 10 9
  let p7 := SingleRuleK3.K3Prog.glueK3 p6 3 9 8
  let p8 := SingleRuleK3.K3Prog.glueK3 p7 4 5 6
  let p9 := SingleRuleK3.K3Prog.glueK3 p8 4 6 7
  let p10 := SingleRuleK3.K3Prog.forgetVertex p9 4
  p10

private def mBimod_106 : MarkedBimodK3Spec :=
  { atomIdx := 7, tau := false, eqT := [], eqB := [], eqI := [(4, 5)],
    nQ := 11, qMap := #[0, 1, 2, 3, 4, 4, 5, 6, 7, 8, 9, 10], repMap := #[0, 1, 2, 3, 4, 6, 7, 8, 9, 10, 11], prog := mBimod_prog_106 }
private def mBimod_prog_107 : K3Prog :=
  let p0 := SingleRuleK3.K3Prog.seedK3 0 1 4
  let p1 := SingleRuleK3.K3Prog.glueK3 p0 0 4 5
  let p2 := SingleRuleK3.K3Prog.glueK3 p1 0 5 6
  let p3 := SingleRuleK3.K3Prog.glueK3 p2 1 4 3
  let p4 := SingleRuleK3.K3Prog.glueK3 p3 1 3 9
  let p5 := SingleRuleK3.K3Prog.glueK3 p4 3 4 2
  let p6 := SingleRuleK3.K3Prog.glueK3 p5 2 4 5
  let p7 := SingleRuleK3.K3Prog.glueK3 p6 2 5 7
  let p8 := SingleRuleK3.K3Prog.glueK3 p7 3 9 8
  let p9 := SingleRuleK3.K3Prog.glueK3 p8 5 6 7
  let p10 := SingleRuleK3.K3Prog.forgetVertex p9 4
  let p11 := SingleRuleK3.K3Prog.forgetVertex p10 5
  p11

private def mBimod_107 : MarkedBimodK3Spec :=
  { atomIdx := 7, tau := false, eqT := [(0, 0)], eqB := [(2, 1)], eqI := [],
    nQ := 10, qMap := #[0, 1, 2, 3, 4, 5, 0, 6, 7, 8, 9, 1], repMap := #[0, 1, 2, 3, 4, 5, 7, 8, 9, 10], prog := mBimod_prog_107 }
private def mBimod_prog_108 : K3Prog :=
  let p0 := SingleRuleK3.K3Prog.seedK3 0 1 4
  let p1 := SingleRuleK3.K3Prog.glueK3 p0 0 4 10
  let p2 := SingleRuleK3.K3Prog.glueK3 p1 1 4 5
  let p3 := SingleRuleK3.K3Prog.glueK3 p2 4 5 3
  let p4 := SingleRuleK3.K3Prog.glueK3 p3 3 4 2
  let p5 := SingleRuleK3.K3Prog.glueK3 p4 2 4 8
  let p6 := SingleRuleK3.K3Prog.glueK3 p5 3 5 6
  let p7 := SingleRuleK3.K3Prog.glueK3 p6 3 6 7
  let p8 := SingleRuleK3.K3Prog.glueK3 p7 4 8 9
  let p9 := SingleRuleK3.K3Prog.glueK3 p8 4 9 10
  let p10 := SingleRuleK3.K3Prog.forgetVertex p9 4
  p10

private def mBimod_108 : MarkedBimodK3Spec :=
  { atomIdx := 7, tau := true, eqT := [], eqB := [], eqI := [(4, 5)],
    nQ := 11, qMap := #[0, 1, 2, 3, 4, 4, 5, 6, 7, 8, 9, 10], repMap := #[0, 1, 2, 3, 4, 6, 7, 8, 9, 10, 11], prog := mBimod_prog_108 }
private def mBimod_prog_109 : K3Prog :=
  let p0 := SingleRuleK3.K3Prog.seedK3 0 1 2
  let p1 := SingleRuleK3.K3Prog.glueK3 p0 0 2 7
  let p2 := SingleRuleK3.K3Prog.glueK3 p1 1 2 5
  let p3 := SingleRuleK3.K3Prog.glueK3 p2 1 5 4
  let p4 := SingleRuleK3.K3Prog.glueK3 p3 2 5 6
  let p5 := SingleRuleK3.K3Prog.glueK3 p4 2 6 7
  let p6 := spokeGadgetFlex p5 0 1 0 3 1000
  let p7 := SingleRuleK3.K3Prog.forgetVertex p6 2
  p7

private def mBimod_109 : MarkedBimodK3Spec :=
  { atomIdx := 8, tau := false, eqT := [], eqB := [], eqI := [(0, 1)],
    nQ := 8, qMap := #[0, 0, 1, 2, 3, 4, 5, 6, 7], repMap := #[0, 2, 3, 4, 5, 6, 7, 8], prog := mBimod_prog_109 }
private def mBimod_prog_110 : K3Prog :=
  let p0 := SingleRuleK3.K3Prog.seedK3 0 1 2
  let p1 := SingleRuleK3.K3Prog.glueK3 p0 0 2 5
  let p2 := SingleRuleK3.K3Prog.glueK3 p1 0 5 4
  let p3 := SingleRuleK3.K3Prog.glueK3 p2 1 2 7
  let p4 := SingleRuleK3.K3Prog.glueK3 p3 2 5 6
  let p5 := SingleRuleK3.K3Prog.glueK3 p4 2 6 7
  let p6 := spokeGadgetFlex p5 0 1 0 3 1000
  let p7 := SingleRuleK3.K3Prog.forgetVertex p6 2
  p7

private def mBimod_110 : MarkedBimodK3Spec :=
  { atomIdx := 8, tau := false, eqT := [], eqB := [], eqI := [(0, 2)],
    nQ := 8, qMap := #[0, 1, 0, 2, 3, 4, 5, 6, 7], repMap := #[0, 1, 3, 4, 5, 6, 7, 8], prog := mBimod_prog_110 }
private def mBimod_prog_111 : K3Prog :=
  let p0 := SingleRuleK3.K3Prog.seedK3 0 1 2
  let p1 := SingleRuleK3.K3Prog.glueK3 p0 0 2 3
  let p2 := SingleRuleK3.K3Prog.glueK3 p1 1 2 5
  let p3 := SingleRuleK3.K3Prog.glueK3 p2 1 5 6
  let p4 := SingleRuleK3.K3Prog.glueK3 p3 2 3 4
  let p5 := SingleRuleK3.K3Prog.glueK3 p4 2 4 5
  let p6 := spokeGadgetFlex p5 0 1 0 7 1000
  let p7 := SingleRuleK3.K3Prog.forgetVertex p6 2
  p7

private def mBimod_111 : MarkedBimodK3Spec :=
  { atomIdx := 8, tau := true, eqT := [], eqB := [], eqI := [(0, 1)],
    nQ := 8, qMap := #[0, 0, 1, 2, 3, 4, 5, 6, 7], repMap := #[0, 2, 3, 4, 5, 6, 7, 8], prog := mBimod_prog_111 }
private def mBimod_prog_112 : K3Prog :=
  let p0 := SingleRuleK3.K3Prog.seedK3 0 1 2
  let p1 := SingleRuleK3.K3Prog.glueK3 p0 0 2 5
  let p2 := SingleRuleK3.K3Prog.glueK3 p1 0 5 6
  let p3 := SingleRuleK3.K3Prog.glueK3 p2 1 2 3
  let p4 := SingleRuleK3.K3Prog.glueK3 p3 2 3 4
  let p5 := SingleRuleK3.K3Prog.glueK3 p4 2 4 5
  let p6 := spokeGadgetFlex p5 0 1 0 7 1000
  let p7 := SingleRuleK3.K3Prog.forgetVertex p6 2
  p7

private def mBimod_112 : MarkedBimodK3Spec :=
  { atomIdx := 8, tau := true, eqT := [], eqB := [], eqI := [(0, 2)],
    nQ := 8, qMap := #[0, 1, 0, 2, 3, 4, 5, 6, 7], repMap := #[0, 1, 3, 4, 5, 6, 7, 8], prog := mBimod_prog_112 }
private def mBimod_prog_113 : K3Prog :=
  let p0 := SingleRuleK3.K3Prog.seedK3 0 1 3
  let p1 := SingleRuleK3.K3Prog.glueK3 p0 0 3 4
  let p2 := SingleRuleK3.K3Prog.glueK3 p1 0 4 2
  let p3 := SingleRuleK3.K3Prog.glueK3 p2 1 3 10
  let p4 := SingleRuleK3.K3Prog.glueK3 p3 2 4 8
  let p5 := SingleRuleK3.K3Prog.glueK3 p4 2 8 7
  let p6 := SingleRuleK3.K3Prog.glueK3 p5 2 7 6
  let p7 := SingleRuleK3.K3Prog.glueK3 p6 3 4 9
  let p8 := SingleRuleK3.K3Prog.glueK3 p7 3 9 10
  let p9 := SingleRuleK3.K3Prog.glueK3 p8 4 8 9
  let p10 := spokeGadgetFlex p9 0 1 0 5 1000
  let p11 := SingleRuleK3.K3Prog.forgetVertex p10 3
  let p12 := SingleRuleK3.K3Prog.forgetVertex p11 4
  p12

private def mBimod_113 : MarkedBimodK3Spec :=
  { atomIdx := 9, tau := false, eqT := [], eqB := [], eqI := [(0, 3)],
    nQ := 11, qMap := #[0, 1, 2, 0, 3, 4, 5, 6, 7, 8, 9, 10], repMap := #[0, 1, 2, 4, 5, 6, 7, 8, 9, 10, 11], prog := mBimod_prog_113 }
private def mBimod_prog_114 : K3Prog :=
  let p0 := SingleRuleK3.K3Prog.seedK3 0 1 2
  let p1 := SingleRuleK3.K3Prog.glueK3 p0 0 2 4
  let p2 := SingleRuleK3.K3Prog.glueK3 p1 0 4 8
  let p3 := SingleRuleK3.K3Prog.glueK3 p2 1 2 3
  let p4 := SingleRuleK3.K3Prog.glueK3 p3 1 3 9
  let p5 := SingleRuleK3.K3Prog.glueK3 p4 2 3 4
  let p6 := SingleRuleK3.K3Prog.glueK3 p5 3 4 8
  let p7 := SingleRuleK3.K3Prog.glueK3 p6 3 8 9
  let p8 := spokeGadgetFlex p7 0 1 0 5 1000
  let p9 := spokeGadgetFlex p8 0 1 0 6 1001
  let p10 := SingleRuleK3.K3Prog.glueK3 p9 0 6 7
  let p11 := SingleRuleK3.K3Prog.forgetVertex p10 2
  let p12 := SingleRuleK3.K3Prog.forgetVertex p11 3
  let p13 := SingleRuleK3.K3Prog.forgetVertex p12 4
  p13

private def mBimod_114 : MarkedBimodK3Spec :=
  { atomIdx := 9, tau := false, eqT := [], eqB := [(2, 2)], eqI := [(0, 2)],
    nQ := 10, qMap := #[0, 1, 0, 2, 3, 4, 5, 6, 7, 0, 8, 9], repMap := #[0, 1, 3, 4, 5, 6, 7, 8, 10, 11], prog := mBimod_prog_114 }
private def mBimod_prog_115 : K3Prog :=
  let p0 := SingleRuleK3.K3Prog.seedK3 0 1 3
  let p1 := SingleRuleK3.K3Prog.glueK3 p0 0 3 4
  let p2 := SingleRuleK3.K3Prog.glueK3 p1 0 4 2
  let p3 := SingleRuleK3.K3Prog.glueK3 p2 1 3 5
  let p4 := SingleRuleK3.K3Prog.glueK3 p3 2 4 7
  let p5 := SingleRuleK3.K3Prog.glueK3 p4 2 7 8
  let p6 := SingleRuleK3.K3Prog.glueK3 p5 2 8 9
  let p7 := SingleRuleK3.K3Prog.glueK3 p6 3 4 6
  let p8 := SingleRuleK3.K3Prog.glueK3 p7 3 5 6
  let p9 := SingleRuleK3.K3Prog.glueK3 p8 4 6 7
  let p10 := spokeGadgetFlex p9 0 1 0 10 1000
  let p11 := SingleRuleK3.K3Prog.forgetVertex p10 3
  let p12 := SingleRuleK3.K3Prog.forgetVertex p11 4
  p12

private def mBimod_115 : MarkedBimodK3Spec :=
  { atomIdx := 9, tau := true, eqT := [], eqB := [], eqI := [(0, 3)],
    nQ := 11, qMap := #[0, 1, 2, 0, 3, 4, 5, 6, 7, 8, 9, 10], repMap := #[0, 1, 2, 4, 5, 6, 7, 8, 9, 10, 11], prog := mBimod_prog_115 }
private def mBimod_prog_116 : K3Prog :=
  let p0 := SingleRuleK3.K3Prog.seedK3 0 1 4
  let p1 := SingleRuleK3.K3Prog.glueK3 p0 0 4 2
  let p2 := SingleRuleK3.K3Prog.glueK3 p1 0 2 6
  let p3 := SingleRuleK3.K3Prog.glueK3 p2 1 4 5
  let p4 := SingleRuleK3.K3Prog.glueK3 p3 1 5 9
  let p5 := SingleRuleK3.K3Prog.glueK3 p4 2 4 3
  let p6 := SingleRuleK3.K3Prog.glueK3 p5 3 4 5
  let p7 := SingleRuleK3.K3Prog.glueK3 p6 3 5 8
  let p8 := SingleRuleK3.K3Prog.glueK3 p7 3 8 7
  let p9 := SingleRuleK3.K3Prog.glueK3 p8 5 8 9
  let p10 := SingleRuleK3.K3Prog.forgetVertex p9 4
  let p11 := SingleRuleK3.K3Prog.forgetVertex p10 5
  p11

private def mBimod_116 : MarkedBimodK3Spec :=
  { atomIdx := 10, tau := false, eqT := [(0, 0)], eqB := [(3, 1)], eqI := [],
    nQ := 10, qMap := #[0, 1, 2, 3, 4, 5, 0, 6, 7, 8, 9, 1], repMap := #[0, 1, 2, 3, 4, 5, 7, 8, 9, 10], prog := mBimod_prog_116 }
private def mBimod_prog_117 : K3Prog :=
  let p0 := SingleRuleK3.K3Prog.seedK3 0 1 2
  let p1 := SingleRuleK3.K3Prog.glueK3 p0 0 2 5
  let p2 := SingleRuleK3.K3Prog.glueK3 p1 1 2 11
  let p3 := SingleRuleK3.K3Prog.glueK3 p2 2 11 4
  let p4 := SingleRuleK3.K3Prog.glueK3 p3 2 4 3
  let p5 := SingleRuleK3.K3Prog.glueK3 p4 2 5 6
  let p6 := SingleRuleK3.K3Prog.glueK3 p5 3 4 9
  let p7 := SingleRuleK3.K3Prog.glueK3 p6 3 9 8
  let p8 := SingleRuleK3.K3Prog.glueK3 p7 3 8 7
  let p9 := SingleRuleK3.K3Prog.glueK3 p8 4 9 10
  let p10 := SingleRuleK3.K3Prog.glueK3 p9 4 10 11
  let p11 := SingleRuleK3.K3Prog.forgetVertex p10 4
  p11

private def mBimod_117 : MarkedBimodK3Spec :=
  { atomIdx := 11, tau := false, eqT := [], eqB := [], eqI := [(2, 4)],
    nQ := 12, qMap := #[0, 1, 2, 3, 2, 4, 5, 6, 7, 8, 9, 10, 11], repMap := #[0, 1, 2, 3, 5, 6, 7, 8, 9, 10, 11, 12], prog := mBimod_prog_117 }
private def mBimod_prog_118 : K3Prog :=
  let p0 := SingleRuleK3.K3Prog.seedK3 0 1 2
  let p1 := SingleRuleK3.K3Prog.glueK3 p0 0 2 11
  let p2 := SingleRuleK3.K3Prog.glueK3 p1 1 2 5
  let p3 := SingleRuleK3.K3Prog.glueK3 p2 2 5 4
  let p4 := SingleRuleK3.K3Prog.glueK3 p3 2 4 3
  let p5 := SingleRuleK3.K3Prog.glueK3 p4 2 11 10
  let p6 := SingleRuleK3.K3Prog.glueK3 p5 3 4 7
  let p7 := SingleRuleK3.K3Prog.glueK3 p6 3 7 8
  let p8 := SingleRuleK3.K3Prog.glueK3 p7 3 8 9
  let p9 := SingleRuleK3.K3Prog.glueK3 p8 4 5 6
  let p10 := SingleRuleK3.K3Prog.glueK3 p9 4 6 7
  let p11 := SingleRuleK3.K3Prog.forgetVertex p10 4
  p11

private def mBimod_118 : MarkedBimodK3Spec :=
  { atomIdx := 11, tau := true, eqT := [], eqB := [], eqI := [(2, 4)],
    nQ := 12, qMap := #[0, 1, 2, 3, 2, 4, 5, 6, 7, 8, 9, 10, 11], repMap := #[0, 1, 2, 3, 5, 6, 7, 8, 9, 10, 11, 12], prog := mBimod_prog_118 }
private def mBimod_prog_119 : K3Prog :=
  let p0 := SingleRuleK3.K3Prog.seedK3 0 1 2
  let p1 := SingleRuleK3.K3Prog.glueK3 p0 0 2 5
  let p2 := SingleRuleK3.K3Prog.glueK3 p1 1 2 11
  let p3 := SingleRuleK3.K3Prog.glueK3 p2 2 11 4
  let p4 := SingleRuleK3.K3Prog.glueK3 p3 2 4 3
  let p5 := SingleRuleK3.K3Prog.glueK3 p4 2 5 6
  let p6 := SingleRuleK3.K3Prog.glueK3 p5 2 6 7
  let p7 := SingleRuleK3.K3Prog.glueK3 p6 3 4 9
  let p8 := SingleRuleK3.K3Prog.glueK3 p7 3 9 8
  let p9 := SingleRuleK3.K3Prog.glueK3 p8 4 9 10
  let p10 := SingleRuleK3.K3Prog.glueK3 p9 4 10 11
  let p11 := SingleRuleK3.K3Prog.forgetVertex p10 4
  p11

private def mBimod_119 : MarkedBimodK3Spec :=
  { atomIdx := 12, tau := false, eqT := [], eqB := [], eqI := [(2, 4)],
    nQ := 12, qMap := #[0, 1, 2, 3, 2, 4, 5, 6, 7, 8, 9, 10, 11], repMap := #[0, 1, 2, 3, 5, 6, 7, 8, 9, 10, 11, 12], prog := mBimod_prog_119 }
private def mBimod_prog_120 : K3Prog :=
  let p0 := SingleRuleK3.K3Prog.seedK3 0 1 4
  let p1 := SingleRuleK3.K3Prog.glueK3 p0 0 4 2
  let p2 := SingleRuleK3.K3Prog.glueK3 p1 0 2 6
  let p3 := SingleRuleK3.K3Prog.glueK3 p2 1 4 5
  let p4 := SingleRuleK3.K3Prog.glueK3 p3 1 5 10
  let p5 := SingleRuleK3.K3Prog.glueK3 p4 2 4 3
  let p6 := SingleRuleK3.K3Prog.glueK3 p5 2 6 7
  let p7 := SingleRuleK3.K3Prog.glueK3 p6 3 4 5
  let p8 := SingleRuleK3.K3Prog.glueK3 p7 3 5 9
  let p9 := SingleRuleK3.K3Prog.glueK3 p8 3 9 8
  let p10 := SingleRuleK3.K3Prog.glueK3 p9 5 9 10
  let p11 := SingleRuleK3.K3Prog.forgetVertex p10 4
  let p12 := SingleRuleK3.K3Prog.forgetVertex p11 5
  p12

private def mBimod_120 : MarkedBimodK3Spec :=
  { atomIdx := 12, tau := false, eqT := [(0, 0)], eqB := [(3, 1)], eqI := [],
    nQ := 11, qMap := #[0, 1, 2, 3, 4, 5, 0, 6, 7, 8, 9, 10, 1], repMap := #[0, 1, 2, 3, 4, 5, 7, 8, 9, 10, 11], prog := mBimod_prog_120 }
private def mBimod_prog_121 : K3Prog :=
  let p0 := SingleRuleK3.K3Prog.seedK3 0 1 2
  let p1 := SingleRuleK3.K3Prog.glueK3 p0 0 2 11
  let p2 := SingleRuleK3.K3Prog.glueK3 p1 1 2 5
  let p3 := SingleRuleK3.K3Prog.glueK3 p2 2 5 4
  let p4 := SingleRuleK3.K3Prog.glueK3 p3 2 4 3
  let p5 := SingleRuleK3.K3Prog.glueK3 p4 2 11 10
  let p6 := SingleRuleK3.K3Prog.glueK3 p5 2 10 9
  let p7 := SingleRuleK3.K3Prog.glueK3 p6 3 4 7
  let p8 := SingleRuleK3.K3Prog.glueK3 p7 3 7 8
  let p9 := SingleRuleK3.K3Prog.glueK3 p8 4 5 6
  let p10 := SingleRuleK3.K3Prog.glueK3 p9 4 6 7
  let p11 := SingleRuleK3.K3Prog.forgetVertex p10 4
  p11

private def mBimod_121 : MarkedBimodK3Spec :=
  { atomIdx := 12, tau := true, eqT := [], eqB := [], eqI := [(2, 4)],
    nQ := 12, qMap := #[0, 1, 2, 3, 2, 4, 5, 6, 7, 8, 9, 10, 11], repMap := #[0, 1, 2, 3, 5, 6, 7, 8, 9, 10, 11, 12], prog := mBimod_prog_121 }
private def mBimod_prog_122 : K3Prog :=
  let p0 := SingleRuleK3.K3Prog.seedK3 0 1 4
  let p1 := SingleRuleK3.K3Prog.glueK3 p0 0 4 2
  let p2 := SingleRuleK3.K3Prog.glueK3 p1 0 2 5
  let p3 := SingleRuleK3.K3Prog.glueK3 p2 1 4 3
  let p4 := SingleRuleK3.K3Prog.glueK3 p3 1 3 6
  let p5 := SingleRuleK3.K3Prog.glueK3 p4 2 3 4
  let p6 := SingleRuleK3.K3Prog.forgetVertex p5 4
  p6

private def mBimod_122 : MarkedBimodK3Spec :=
  { atomIdx := 13, tau := false, eqT := [(0, 0)], eqB := [(1, 1)], eqI := [],
    nQ := 7, qMap := #[0, 1, 2, 3, 4, 0, 5, 6, 1], repMap := #[0, 1, 2, 3, 4, 6, 7], prog := mBimod_prog_122 }
private def mBimod_prog_123 : K3Prog :=
  let p0 := SingleRuleK3.K3Prog.seedK3 0 1 4
  let p1 := SingleRuleK3.K3Prog.glueK3 p0 0 4 2
  let p2 := SingleRuleK3.K3Prog.glueK3 p1 0 2 5
  let p3 := SingleRuleK3.K3Prog.glueK3 p2 1 4 11
  let p4 := SingleRuleK3.K3Prog.glueK3 p3 2 4 3
  let p5 := SingleRuleK3.K3Prog.glueK3 p4 2 5 6
  let p6 := SingleRuleK3.K3Prog.glueK3 p5 2 6 7
  let p7 := SingleRuleK3.K3Prog.glueK3 p6 3 4 10
  let p8 := SingleRuleK3.K3Prog.glueK3 p7 3 10 9
  let p9 := SingleRuleK3.K3Prog.glueK3 p8 3 9 8
  let p10 := SingleRuleK3.K3Prog.glueK3 p9 4 10 11
  let p11 := SingleRuleK3.K3Prog.forgetVertex p10 4
  p11

private def mBimod_123 : MarkedBimodK3Spec :=
  { atomIdx := 14, tau := false, eqT := [], eqB := [], eqI := [(4, 5)],
    nQ := 12, qMap := #[0, 1, 2, 3, 4, 4, 5, 6, 7, 8, 9, 10, 11], repMap := #[0, 1, 2, 3, 4, 6, 7, 8, 9, 10, 11, 12], prog := mBimod_prog_123 }
private def mBimod_prog_124 : K3Prog :=
  let p0 := SingleRuleK3.K3Prog.seedK3 0 1 4
  let p1 := SingleRuleK3.K3Prog.glueK3 p0 0 4 12
  let p2 := SingleRuleK3.K3Prog.glueK3 p1 1 4 6
  let p3 := SingleRuleK3.K3Prog.glueK3 p2 4 12 2
  let p4 := SingleRuleK3.K3Prog.glueK3 p3 2 4 3
  let p5 := SingleRuleK3.K3Prog.glueK3 p4 2 12 11
  let p6 := SingleRuleK3.K3Prog.glueK3 p5 2 11 10
  let p7 := SingleRuleK3.K3Prog.glueK3 p6 3 4 5
  let p8 := SingleRuleK3.K3Prog.glueK3 p7 3 5 9
  let p9 := SingleRuleK3.K3Prog.glueK3 p8 4 5 8
  let p10 := SingleRuleK3.K3Prog.glueK3 p9 4 6 7
  let p11 := SingleRuleK3.K3Prog.glueK3 p10 4 7 8
  let p12 := SingleRuleK3.K3Prog.glueK3 p11 5 8 9
  let p13 := SingleRuleK3.K3Prog.forgetVertex p12 4
  let p14 := SingleRuleK3.K3Prog.forgetVertex p13 5
  p14

private def mBimod_124 : MarkedBimodK3Spec :=
  { atomIdx := 15, tau := true, eqT := [], eqB := [], eqI := [(4, 6)],
    nQ := 13, qMap := #[0, 1, 2, 3, 4, 5, 4, 6, 7, 8, 9, 10, 11, 12], repMap := #[0, 1, 2, 3, 4, 5, 7, 8, 9, 10, 11, 12, 13], prog := mBimod_prog_124 }
private def mBimod_prog_125 : K3Prog :=
  let p0 := SingleRuleK3.K3Prog.seedK3 0 1 3
  let p1 := SingleRuleK3.K3Prog.glueK3 p0 0 3 2
  let p2 := SingleRuleK3.K3Prog.glueK3 p1 1 3 5
  let p3 := SingleRuleK3.K3Prog.glueK3 p2 2 3 4
  let p4 := SingleRuleK3.K3Prog.glueK3 p3 2 4 8
  let p5 := SingleRuleK3.K3Prog.glueK3 p4 3 4 5
  let p6 := SingleRuleK3.K3Prog.glueK3 p5 4 5 6
  let p7 := SingleRuleK3.K3Prog.glueK3 p6 4 5 10
  let p8 := SingleRuleK3.K3Prog.glueK3 p7 4 6 10
  let p9 := spokeGadgetFlex p8 0 1 0 7 1000
  let p10 := spokeGadgetFlex p9 4 2 4 9 1001
  let p11 := spokeGadgetFlex p10 5 1 5 11 1002
  let p12 := SingleRuleK3.K3Prog.forgetVertex p11 3
  let p13 := SingleRuleK3.K3Prog.forgetVertex p12 6
  p13

private def mBimod_125 : MarkedBimodK3Spec :=
  { atomIdx := 19, tau := false, eqT := [], eqB := [(1, 4), (3, 4), (5, 5), (7, 5)], eqI := [],
    nQ := 12, qMap := #[0, 1, 2, 3, 4, 5, 6, 7, 8, 4, 9, 4, 10, 5, 11, 5], repMap := #[0, 1, 2, 3, 4, 5, 6, 7, 8, 10, 12, 14], prog := mBimod_prog_125 }
private def mBimod_prog_126 : K3Prog :=
  let p0 := SingleRuleK3.K3Prog.seedK3 0 1 3
  let p1 := SingleRuleK3.K3Prog.glueK3 p0 0 3 2
  let p2 := SingleRuleK3.K3Prog.glueK3 p1 1 3 5
  let p3 := SingleRuleK3.K3Prog.glueK3 p2 2 3 4
  let p4 := SingleRuleK3.K3Prog.glueK3 p3 2 4 10
  let p5 := SingleRuleK3.K3Prog.glueK3 p4 3 4 5
  let p6 := SingleRuleK3.K3Prog.glueK3 p5 4 5 6
  let p7 := SingleRuleK3.K3Prog.glueK3 p6 4 5 8
  let p8 := SingleRuleK3.K3Prog.glueK3 p7 4 6 8
  let p9 := spokeGadgetFlex p8 0 1 0 11 1000
  let p10 := spokeGadgetFlex p9 4 2 4 9 1001
  let p11 := spokeGadgetFlex p10 5 1 5 7 1002
  let p12 := SingleRuleK3.K3Prog.forgetVertex p11 3
  let p13 := SingleRuleK3.K3Prog.forgetVertex p12 6
  p13

private def mBimod_126 : MarkedBimodK3Spec :=
  { atomIdx := 19, tau := true, eqT := [(4, 4), (6, 4), (0, 5), (2, 5)], eqB := [], eqI := [],
    nQ := 12, qMap := #[0, 1, 2, 3, 4, 5, 6, 5, 7, 5, 8, 4, 9, 4, 10, 11], repMap := #[0, 1, 2, 3, 4, 5, 6, 8, 10, 12, 14, 15], prog := mBimod_prog_126 }
private def mBimod_prog_127 : K3Prog :=
  let p0 := SingleRuleK3.K3Prog.seedK3 0 1 2
  let p1 := SingleRuleK3.K3Prog.glueK3 p0 0 2 4
  let p2 := SingleRuleK3.K3Prog.glueK3 p1 0 4 5
  let p3 := SingleRuleK3.K3Prog.glueK3 p2 1 2 3
  let p4 := SingleRuleK3.K3Prog.glueK3 p3 1 3 9
  let p5 := SingleRuleK3.K3Prog.glueK3 p4 2 4 6
  let p6 := SingleRuleK3.K3Prog.glueK3 p5 3 9 8
  let p7 := SingleRuleK3.K3Prog.glueK3 p6 3 8 7
  let p8 := SingleRuleK3.K3Prog.glueK3 p7 4 5 6
  let p9 := SingleRuleK3.K3Prog.forgetVertex p8 4
  p9

private def mBimod_127 : MarkedBimodK3Spec :=
  { atomIdx := 20, tau := false, eqT := [], eqB := [], eqI := [(2, 4)],
    nQ := 10, qMap := #[0, 1, 2, 3, 2, 4, 5, 6, 7, 8, 9], repMap := #[0, 1, 2, 3, 5, 6, 7, 8, 9, 10], prog := mBimod_prog_127 }
private def mBimod_prog_128 : K3Prog :=
  let p0 := SingleRuleK3.K3Prog.seedK3 0 1 6
  let p1 := SingleRuleK3.K3Prog.glueK3 p0 1 6 2
  let p2 := SingleRuleK3.K3Prog.glueK3 p1 1 2 3
  let p3 := SingleRuleK3.K3Prog.glueK3 p2 1 3 9
  let p4 := SingleRuleK3.K3Prog.glueK3 p3 1 9 5
  let p5 := SingleRuleK3.K3Prog.glueK3 p4 1 5 4
  let p6 := SingleRuleK3.K3Prog.glueK3 p5 1 4 13
  let p7 := SingleRuleK3.K3Prog.glueK3 p6 2 6 7
  let p8 := SingleRuleK3.K3Prog.glueK3 p7 3 9 8
  let p9 := SingleRuleK3.K3Prog.glueK3 p8 4 5 11
  let p10 := SingleRuleK3.K3Prog.glueK3 p9 4 11 12
  let p11 := SingleRuleK3.K3Prog.glueK3 p10 4 12 13
  let p12 := SingleRuleK3.K3Prog.glueK3 p11 5 9 10
  let p13 := SingleRuleK3.K3Prog.glueK3 p12 5 10 11
  let p14 := SingleRuleK3.K3Prog.forgetVertex p13 4
  let p15 := SingleRuleK3.K3Prog.forgetVertex p14 5
  p15

private def mBimod_128 : MarkedBimodK3Spec :=
  { atomIdx := 21, tau := false, eqT := [], eqB := [], eqI := [(1, 4)],
    nQ := 14, qMap := #[0, 1, 2, 3, 1, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13], repMap := #[0, 1, 2, 3, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14], prog := mBimod_prog_128 }
private def mBimod_prog_129 : K3Prog :=
  let p0 := SingleRuleK3.K3Prog.seedK3 0 1 4
  let p1 := SingleRuleK3.K3Prog.glueK3 p0 0 4 6
  let p2 := SingleRuleK3.K3Prog.glueK3 p1 1 4 5
  let p3 := SingleRuleK3.K3Prog.glueK3 p2 1 5 11
  let p4 := SingleRuleK3.K3Prog.glueK3 p3 1 11 12
  let p5 := SingleRuleK3.K3Prog.glueK3 p4 1 12 13
  let p6 := SingleRuleK3.K3Prog.glueK3 p5 4 6 2
  let p7 := SingleRuleK3.K3Prog.glueK3 p6 2 4 3
  let p8 := SingleRuleK3.K3Prog.glueK3 p7 2 6 7
  let p9 := SingleRuleK3.K3Prog.glueK3 p8 3 4 9
  let p10 := SingleRuleK3.K3Prog.glueK3 p9 3 9 8
  let p11 := SingleRuleK3.K3Prog.glueK3 p10 4 5 9
  let p12 := SingleRuleK3.K3Prog.glueK3 p11 5 9 10
  let p13 := SingleRuleK3.K3Prog.glueK3 p12 5 10 11
  let p14 := SingleRuleK3.K3Prog.forgetVertex p13 4
  let p15 := SingleRuleK3.K3Prog.forgetVertex p14 5
  p15

private def mBimod_129 : MarkedBimodK3Spec :=
  { atomIdx := 21, tau := false, eqT := [], eqB := [], eqI := [(1, 5)],
    nQ := 14, qMap := #[0, 1, 2, 3, 4, 1, 5, 6, 7, 8, 9, 10, 11, 12, 13], repMap := #[0, 1, 2, 3, 4, 6, 7, 8, 9, 10, 11, 12, 13, 14], prog := mBimod_prog_129 }
private def mBimod_prog_130 : K3Prog :=
  let p0 := SingleRuleK3.K3Prog.seedK3 0 1 2
  let p1 := SingleRuleK3.K3Prog.glueK3 p0 0 2 5
  let p2 := SingleRuleK3.K3Prog.glueK3 p1 1 2 3
  let p3 := SingleRuleK3.K3Prog.glueK3 p2 1 3 4
  let p4 := SingleRuleK3.K3Prog.glueK3 p3 1 4 12
  let p5 := SingleRuleK3.K3Prog.glueK3 p4 2 5 6
  let p6 := SingleRuleK3.K3Prog.glueK3 p5 2 6 7
  let p7 := SingleRuleK3.K3Prog.glueK3 p6 3 4 10
  let p8 := SingleRuleK3.K3Prog.glueK3 p7 3 10 9
  let p9 := SingleRuleK3.K3Prog.glueK3 p8 3 9 8
  let p10 := SingleRuleK3.K3Prog.glueK3 p9 4 10 11
  let p11 := SingleRuleK3.K3Prog.glueK3 p10 4 11 12
  let p12 := SingleRuleK3.K3Prog.forgetVertex p11 4
  p12

private def mBimod_130 : MarkedBimodK3Spec :=
  { atomIdx := 23, tau := false, eqT := [], eqB := [], eqI := [(1, 4)],
    nQ := 13, qMap := #[0, 1, 2, 3, 1, 4, 5, 6, 7, 8, 9, 10, 11, 12], repMap := #[0, 1, 2, 3, 5, 6, 7, 8, 9, 10, 11, 12, 13], prog := mBimod_prog_130 }
private def mBimod_prog_131 : K3Prog :=
  let p0 := SingleRuleK3.K3Prog.seedK3 0 1 3
  let p1 := SingleRuleK3.K3Prog.glueK3 p0 0 3 6
  let p2 := SingleRuleK3.K3Prog.glueK3 p1 1 3 13
  let p3 := SingleRuleK3.K3Prog.glueK3 p2 3 6 2
  let p4 := SingleRuleK3.K3Prog.glueK3 p3 2 6 7
  let p5 := SingleRuleK3.K3Prog.glueK3 p4 2 7 8
  let p6 := SingleRuleK3.K3Prog.glueK3 p5 3 13 5
  let p7 := SingleRuleK3.K3Prog.glueK3 p6 3 5 4
  let p8 := SingleRuleK3.K3Prog.glueK3 p7 3 4 9
  let p9 := SingleRuleK3.K3Prog.glueK3 p8 4 5 11
  let p10 := SingleRuleK3.K3Prog.glueK3 p9 4 9 10
  let p11 := SingleRuleK3.K3Prog.glueK3 p10 4 10 11
  let p12 := SingleRuleK3.K3Prog.glueK3 p11 5 11 12
  let p13 := SingleRuleK3.K3Prog.glueK3 p12 5 12 13
  let p14 := SingleRuleK3.K3Prog.forgetVertex p13 4
  let p15 := SingleRuleK3.K3Prog.forgetVertex p14 5
  p15

private def mBimod_131 : MarkedBimodK3Spec :=
  { atomIdx := 24, tau := false, eqT := [], eqB := [], eqI := [(3, 4)],
    nQ := 14, qMap := #[0, 1, 2, 3, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13], repMap := #[0, 1, 2, 3, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14], prog := mBimod_prog_131 }
private def mBimod_prog_132 : K3Prog :=
  let p0 := SingleRuleK3.K3Prog.seedK3 0 1 3
  let p1 := SingleRuleK3.K3Prog.glueK3 p0 0 3 13
  let p2 := SingleRuleK3.K3Prog.glueK3 p1 1 3 6
  let p3 := SingleRuleK3.K3Prog.glueK3 p2 3 13 2
  let p4 := SingleRuleK3.K3Prog.glueK3 p3 2 13 12
  let p5 := SingleRuleK3.K3Prog.glueK3 p4 2 12 11
  let p6 := SingleRuleK3.K3Prog.glueK3 p5 3 6 5
  let p7 := SingleRuleK3.K3Prog.glueK3 p6 3 5 4
  let p8 := SingleRuleK3.K3Prog.glueK3 p7 3 4 10
  let p9 := SingleRuleK3.K3Prog.glueK3 p8 4 5 8
  let p10 := SingleRuleK3.K3Prog.glueK3 p9 4 8 9
  let p11 := SingleRuleK3.K3Prog.glueK3 p10 4 9 10
  let p12 := SingleRuleK3.K3Prog.glueK3 p11 5 6 7
  let p13 := SingleRuleK3.K3Prog.glueK3 p12 5 7 8
  let p14 := SingleRuleK3.K3Prog.forgetVertex p13 4
  let p15 := SingleRuleK3.K3Prog.forgetVertex p14 5
  p15

private def mBimod_132 : MarkedBimodK3Spec :=
  { atomIdx := 24, tau := true, eqT := [], eqB := [], eqI := [(3, 4)],
    nQ := 14, qMap := #[0, 1, 2, 3, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13], repMap := #[0, 1, 2, 3, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14], prog := mBimod_prog_132 }
private def mBimod_prog_133 : K3Prog :=
  let p0 := SingleRuleK3.K3Prog.seedK3 0 1 4
  let p1 := SingleRuleK3.K3Prog.glueK3 p0 0 4 9
  let p2 := SingleRuleK3.K3Prog.glueK3 p1 1 4 10
  let p3 := SingleRuleK3.K3Prog.glueK3 p2 4 9 10
  let p4 := spokeGadgetFlex p3 0 1 0 2 1000
  let p5 := SingleRuleK3.K3Prog.glueK3 p4 0 2 3
  let p6 := SingleRuleK3.K3Prog.glueK3 p5 0 2 7
  let p7 := SingleRuleK3.K3Prog.glueK3 p6 0 3 8
  let p8 := spokeGadgetFlex p7 0 1 0 5 1001
  let p9 := SingleRuleK3.K3Prog.glueK3 p8 0 5 6
  let p10 := SingleRuleK3.K3Prog.forgetVertex p9 4
  let p11 := SingleRuleK3.K3Prog.forgetVertex p10 5
  p11

private def mBimod_133 : MarkedBimodK3Spec :=
  { atomIdx := 25, tau := false, eqT := [(0, 0), (2, 4)], eqB := [(1, 4)], eqI := [(0, 4)],
    nQ := 11, qMap := #[0, 1, 2, 3, 0, 4, 5, 0, 6, 0, 7, 8, 0, 9, 10], repMap := #[0, 1, 2, 3, 5, 6, 8, 10, 11, 13, 14], prog := mBimod_prog_133 }
private def mBimod_prog_134 : K3Prog :=
  let p0 := SingleRuleK3.K3Prog.seedK3 0 1 4
  let p1 := SingleRuleK3.K3Prog.glueK3 p0 0 4 10
  let p2 := SingleRuleK3.K3Prog.glueK3 p1 1 4 11
  let p3 := SingleRuleK3.K3Prog.glueK3 p2 4 10 11
  let p4 := spokeGadgetFlex p3 0 1 0 2 1000
  let p5 := SingleRuleK3.K3Prog.glueK3 p4 0 2 3
  let p6 := SingleRuleK3.K3Prog.glueK3 p5 0 2 8
  let p7 := SingleRuleK3.K3Prog.glueK3 p6 0 3 9
  let p8 := spokeGadgetFlex p7 0 1 0 5 1001
  let p9 := SingleRuleK3.K3Prog.glueK3 p8 0 5 6
  let p10 := SingleRuleK3.K3Prog.glueK3 p9 0 5 7
  let p11 := SingleRuleK3.K3Prog.glueK3 p10 0 6 7
  let p12 := SingleRuleK3.K3Prog.forgetVertex p11 4
  let p13 := SingleRuleK3.K3Prog.forgetVertex p12 5
  p13

private def mBimod_134 : MarkedBimodK3Spec :=
  { atomIdx := 25, tau := false, eqT := [(2, 4)], eqB := [(1, 4)], eqI := [(0, 4)],
    nQ := 12, qMap := #[0, 1, 2, 3, 0, 4, 5, 6, 7, 0, 8, 9, 0, 10, 11], repMap := #[0, 1, 2, 3, 5, 6, 7, 8, 10, 11, 13, 14], prog := mBimod_prog_134 }
private def mBimod_prog_135 : K3Prog :=
  let p0 := SingleRuleK3.K3Prog.seedK3 1 2 3
  let p1 := SingleRuleK3.K3Prog.glueK3 p0 1 2 10
  let p2 := SingleRuleK3.K3Prog.glueK3 p1 1 3 6
  let p3 := SingleRuleK3.K3Prog.glueK3 p2 1 6 5
  let p4 := SingleRuleK3.K3Prog.glueK3 p3 2 3 8
  let p5 := SingleRuleK3.K3Prog.glueK3 p4 2 8 9
  let p6 := SingleRuleK3.K3Prog.glueK3 p5 2 9 10
  let p7 := SingleRuleK3.K3Prog.glueK3 p6 3 6 7
  let p8 := SingleRuleK3.K3Prog.glueK3 p7 3 7 8
  let p9 := spokeGadgetFlex p8 1 2 1 0 1000
  let p10 := spokeGadgetFlex p9 0 1 0 4 1001
  let p11 := SingleRuleK3.K3Prog.forgetVertex p10 2
  let p12 := SingleRuleK3.K3Prog.forgetVertex p11 3
  p12

private def mBimod_135 : MarkedBimodK3Spec :=
  { atomIdx := 26, tau := false, eqT := [], eqB := [], eqI := [(1, 2)],
    nQ := 11, qMap := #[0, 1, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10], repMap := #[0, 1, 3, 4, 5, 6, 7, 8, 9, 10, 11], prog := mBimod_prog_135 }
private def mBimod_prog_136 : K3Prog :=
  let p0 := SingleRuleK3.K3Prog.seedK3 1 2 3
  let p1 := SingleRuleK3.K3Prog.glueK3 p0 1 2 4
  let p2 := SingleRuleK3.K3Prog.glueK3 p1 1 3 8
  let p3 := SingleRuleK3.K3Prog.glueK3 p2 1 8 9
  let p4 := SingleRuleK3.K3Prog.glueK3 p3 2 3 6
  let p5 := SingleRuleK3.K3Prog.glueK3 p4 2 4 5
  let p6 := SingleRuleK3.K3Prog.glueK3 p5 2 5 6
  let p7 := SingleRuleK3.K3Prog.glueK3 p6 3 6 7
  let p8 := SingleRuleK3.K3Prog.glueK3 p7 3 7 8
  let p9 := spokeGadgetFlex p8 1 2 1 0 1000
  let p10 := spokeGadgetFlex p9 0 1 0 10 1001
  let p11 := SingleRuleK3.K3Prog.forgetVertex p10 2
  let p12 := SingleRuleK3.K3Prog.forgetVertex p11 3
  p12

private def mBimod_136 : MarkedBimodK3Spec :=
  { atomIdx := 26, tau := true, eqT := [], eqB := [], eqI := [(1, 2)],
    nQ := 11, qMap := #[0, 1, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10], repMap := #[0, 1, 3, 4, 5, 6, 7, 8, 9, 10, 11], prog := mBimod_prog_136 }
private def mBimod_prog_137 : K3Prog :=
  let p0 := SingleRuleK3.K3Prog.seedK3 1 2 3
  let p1 := SingleRuleK3.K3Prog.glueK3 p0 1 2 4
  let p2 := SingleRuleK3.K3Prog.glueK3 p1 1 3 7
  let p3 := SingleRuleK3.K3Prog.glueK3 p2 2 3 5
  let p4 := SingleRuleK3.K3Prog.glueK3 p3 2 4 5
  let p5 := SingleRuleK3.K3Prog.glueK3 p4 3 5 6
  let p6 := SingleRuleK3.K3Prog.glueK3 p5 3 6 7
  let p7 := spokeGadgetFlex p6 1 2 1 0 1000
  let p8 := spokeGadgetFlex p7 0 1 0 9 1001
  let p9 := spokeGadgetFlex p8 1 0 1 8 1002
  let p10 := SingleRuleK3.K3Prog.forgetVertex p9 2
  let p11 := SingleRuleK3.K3Prog.forgetVertex p10 3
  p11

private def mBimod_137 : MarkedBimodK3Spec :=
  { atomIdx := 27, tau := true, eqT := [(4, 2)], eqB := [], eqI := [(1, 2)],
    nQ := 10, qMap := #[0, 1, 1, 2, 3, 4, 5, 6, 7, 1, 8, 9], repMap := #[0, 1, 3, 4, 5, 6, 7, 8, 10, 11], prog := mBimod_prog_137 }
private def mBimod_prog_138 : K3Prog :=
  let p0 := SingleRuleK3.K3Prog.seedK3 0 1 3
  let p1 := SingleRuleK3.K3Prog.glueK3 p0 0 3 2
  let p2 := SingleRuleK3.K3Prog.glueK3 p1 1 3 15
  let p3 := SingleRuleK3.K3Prog.glueK3 p2 2 3 10
  let p4 := SingleRuleK3.K3Prog.glueK3 p3 2 10 9
  let p5 := SingleRuleK3.K3Prog.glueK3 p4 3 10 4
  let p6 := SingleRuleK3.K3Prog.glueK3 p5 3 4 5
  let p7 := SingleRuleK3.K3Prog.glueK3 p6 3 5 15
  let p8 := SingleRuleK3.K3Prog.glueK3 p7 4 5 6
  let p9 := SingleRuleK3.K3Prog.glueK3 p8 4 6 11
  let p10 := SingleRuleK3.K3Prog.glueK3 p9 4 10 11
  let p11 := SingleRuleK3.K3Prog.glueK3 p10 5 6 13
  let p12 := SingleRuleK3.K3Prog.glueK3 p11 5 13 14
  let p13 := SingleRuleK3.K3Prog.glueK3 p12 5 14 15
  let p14 := SingleRuleK3.K3Prog.glueK3 p13 6 11 12
  let p15 := SingleRuleK3.K3Prog.glueK3 p14 6 12 13
  let p16 := spokeGadgetFlex p15 0 1 0 7 1000
  let p17 := SingleRuleK3.K3Prog.glueK3 p16 0 7 8
  let p18 := SingleRuleK3.K3Prog.forgetVertex p17 3
  let p19 := SingleRuleK3.K3Prog.forgetVertex p18 4
  let p20 := SingleRuleK3.K3Prog.forgetVertex p19 5
  let p21 := SingleRuleK3.K3Prog.forgetVertex p20 6
  p21

private def mBimod_138 : MarkedBimodK3Spec :=
  { atomIdx := 30, tau := false, eqT := [], eqB := [], eqI := [(0, 2)],
    nQ := 16, qMap := #[0, 1, 0, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15], repMap := #[0, 1, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16], prog := mBimod_prog_138 }
private def mBimod_prog_139 : K3Prog :=
  let p0 := SingleRuleK3.K3Prog.seedK3 0 1 4
  let p1 := SingleRuleK3.K3Prog.glueK3 p0 0 4 13
  let p2 := SingleRuleK3.K3Prog.glueK3 p1 1 4 7
  let p3 := SingleRuleK3.K3Prog.glueK3 p2 4 13 2
  let p4 := SingleRuleK3.K3Prog.glueK3 p3 2 4 5
  let p5 := SingleRuleK3.K3Prog.glueK3 p4 2 5 3
  let p6 := SingleRuleK3.K3Prog.glueK3 p5 2 13 12
  let p7 := SingleRuleK3.K3Prog.glueK3 p6 2 12 11
  let p8 := SingleRuleK3.K3Prog.glueK3 p7 3 5 6
  let p9 := SingleRuleK3.K3Prog.glueK3 p8 3 6 9
  let p10 := SingleRuleK3.K3Prog.glueK3 p9 3 9 10
  let p11 := SingleRuleK3.K3Prog.glueK3 p10 4 5 6
  let p12 := SingleRuleK3.K3Prog.glueK3 p11 4 6 8
  let p13 := SingleRuleK3.K3Prog.glueK3 p12 4 7 8
  let p14 := SingleRuleK3.K3Prog.glueK3 p13 6 8 9
  let p15 := SingleRuleK3.K3Prog.forgetVertex p14 4
  let p16 := SingleRuleK3.K3Prog.forgetVertex p15 5
  let p17 := SingleRuleK3.K3Prog.forgetVertex p16 6
  p17

private def mBimod_139 : MarkedBimodK3Spec :=
  { atomIdx := 32, tau := true, eqT := [], eqB := [], eqI := [(4, 6)],
    nQ := 14, qMap := #[0, 1, 2, 3, 4, 5, 4, 6, 7, 8, 9, 10, 11, 12, 13], repMap := #[0, 1, 2, 3, 4, 5, 7, 8, 9, 10, 11, 12, 13, 14], prog := mBimod_prog_139 }
private def mBimod_prog_140 : K3Prog :=
  let p0 := SingleRuleK3.K3Prog.seedK3 0 1 3
  let p1 := SingleRuleK3.K3Prog.glueK3 p0 0 3 11
  let p2 := SingleRuleK3.K3Prog.glueK3 p1 1 3 5
  let p3 := SingleRuleK3.K3Prog.glueK3 p2 3 11 2
  let p4 := SingleRuleK3.K3Prog.glueK3 p3 2 3 4
  let p5 := SingleRuleK3.K3Prog.glueK3 p4 2 4 7
  let p6 := SingleRuleK3.K3Prog.glueK3 p5 2 7 8
  let p7 := SingleRuleK3.K3Prog.glueK3 p6 2 11 10
  let p8 := SingleRuleK3.K3Prog.glueK3 p7 2 10 9
  let p9 := SingleRuleK3.K3Prog.glueK3 p8 3 4 5
  let p10 := SingleRuleK3.K3Prog.glueK3 p9 4 5 6
  let p11 := SingleRuleK3.K3Prog.glueK3 p10 4 6 7
  let p12 := SingleRuleK3.K3Prog.forgetVertex p11 3
  let p13 := SingleRuleK3.K3Prog.forgetVertex p12 4
  p13

private def mBimod_140 : MarkedBimodK3Spec :=
  { atomIdx := 33, tau := true, eqT := [(4, 3)], eqB := [], eqI := [(2, 3), (3, 5)],
    nQ := 12, qMap := #[0, 1, 2, 2, 3, 2, 4, 5, 6, 7, 8, 2, 9, 10, 11], repMap := #[0, 1, 2, 4, 6, 7, 8, 9, 10, 12, 13, 14], prog := mBimod_prog_140 }
private def mBimod_prog_141 : K3Prog :=
  let p0 := SingleRuleK3.K3Prog.seedK3 0 1 4
  let p1 := SingleRuleK3.K3Prog.glueK3 p0 0 4 2
  let p2 := SingleRuleK3.K3Prog.glueK3 p1 0 2 7
  let p3 := SingleRuleK3.K3Prog.glueK3 p2 1 4 5
  let p4 := SingleRuleK3.K3Prog.glueK3 p3 1 5 14
  let p5 := SingleRuleK3.K3Prog.glueK3 p4 2 4 5
  let p6 := SingleRuleK3.K3Prog.glueK3 p5 2 5 6
  let p7 := SingleRuleK3.K3Prog.glueK3 p6 2 6 3
  let p8 := SingleRuleK3.K3Prog.glueK3 p7 2 7 8
  let p9 := SingleRuleK3.K3Prog.glueK3 p8 2 8 9
  let p10 := SingleRuleK3.K3Prog.glueK3 p9 3 6 12
  let p11 := SingleRuleK3.K3Prog.glueK3 p10 3 12 11
  let p12 := SingleRuleK3.K3Prog.glueK3 p11 3 11 10
  let p13 := SingleRuleK3.K3Prog.glueK3 p12 5 6 14
  let p14 := SingleRuleK3.K3Prog.glueK3 p13 6 12 13
  let p15 := SingleRuleK3.K3Prog.glueK3 p14 6 13 14
  let p16 := SingleRuleK3.K3Prog.forgetVertex p15 4
  let p17 := SingleRuleK3.K3Prog.forgetVertex p16 5
  let p18 := SingleRuleK3.K3Prog.forgetVertex p17 6
  p18

private def mBimod_141 : MarkedBimodK3Spec :=
  { atomIdx := 34, tau := false, eqT := [], eqB := [], eqI := [(2, 6)],
    nQ := 15, qMap := #[0, 1, 2, 3, 4, 5, 2, 6, 7, 8, 9, 10, 11, 12, 13, 14], repMap := #[0, 1, 2, 3, 4, 5, 7, 8, 9, 10, 11, 12, 13, 14, 15], prog := mBimod_prog_141 }
private def mBimod_prog_142 : K3Prog :=
  let p0 := SingleRuleK3.K3Prog.seedK3 0 2 3
  let p1 := SingleRuleK3.K3Prog.glueK3 p0 2 3 4
  let p2 := spokeGadgetFlex p1 0 2 0 1 1000
  p2

private def mBimod_142 : MarkedBimodK3Spec :=
  { atomIdx := 37, tau := true, eqT := [(0, 0)], eqB := [(0, 0)], eqI := [],
    nQ := 5, qMap := #[0, 1, 2, 0, 3, 4, 0], repMap := #[0, 1, 2, 4, 5], prog := mBimod_prog_142 }
private def mBimod_prog_143 : K3Prog :=
  let p0 := SingleRuleK3.K3Prog.seedK3 0 2 3
  let p1 := spokeGadgetFlex p0 0 2 0 1 1000
  p1

private def mBimod_143 : MarkedBimodK3Spec :=
  { atomIdx := 38, tau := true, eqT := [(0, 0)], eqB := [(0, 0)], eqI := [],
    nQ := 4, qMap := #[0, 1, 2, 0, 3, 0], repMap := #[0, 1, 2, 4], prog := mBimod_prog_143 }
private def mCapR_prog_0 : K3Prog :=
  let p0 := SingleRuleK3.K3Prog.seedK3 0 1 2
  let p1 := SingleRuleK3.K3Prog.glueK3 p0 0 1 4
  let p2 := SingleRuleK3.K3Prog.glueK3 p1 1 2 3
  let p3 := SingleRuleK3.K3Prog.glueK3 p2 1 3 4
  let p4 := SingleRuleK3.K3Prog.forgetVertex p3 1
  p4

private def mCapR_0 : MarkedCapK3Spec :=
  { atomIdx := 0, tau := false, eqR := [], eqI := [(0, 1)],
    nQ := 5, qMap := #[0, 0, 1, 2, 3, 4], repMap := #[0, 2, 3, 4, 5], prog := mCapR_prog_0 }
private def mCapR_prog_1 : K3Prog :=
  let p0 := SingleRuleK3.K3Prog.seedK3 0 1 4
  let p1 := SingleRuleK3.K3Prog.glueK3 p0 0 4 3
  let p2 := SingleRuleK3.K3Prog.glueK3 p1 0 3 2
  p2

private def mCapR_1 : MarkedCapK3Spec :=
  { atomIdx := 0, tau := false, eqR := [], eqI := [(0, 2)],
    nQ := 5, qMap := #[0, 1, 0, 2, 3, 4], repMap := #[0, 1, 3, 4, 5], prog := mCapR_prog_1 }
private def mCapR_prog_2 : K3Prog :=
  let p0 := SingleRuleK3.K3Prog.seedK3 0 1 2
  let p1 := SingleRuleK3.K3Prog.glueK3 p0 1 2 3
  let p2 := SingleRuleK3.K3Prog.glueK3 p1 1 3 4
  p2

private def mCapR_2 : MarkedCapK3Spec :=
  { atomIdx := 0, tau := false, eqR := [], eqI := [(1, 2)],
    nQ := 5, qMap := #[0, 1, 1, 2, 3, 4], repMap := #[0, 1, 3, 4, 5], prog := mCapR_prog_2 }
private def mCapR_prog_3 : K3Prog :=
  let p0 := SingleRuleK3.K3Prog.seedK3 0 1 2
  let p1 := SingleRuleK3.K3Prog.glueK3 p0 0 2 3
  let p2 := SingleRuleK3.K3Prog.glueK3 p1 1 2 4
  let p3 := SingleRuleK3.K3Prog.glueK3 p2 2 3 4
  let p4 := SingleRuleK3.K3Prog.forgetVertex p3 2
  p4

private def mCapR_3 : MarkedCapK3Spec :=
  { atomIdx := 0, tau := false, eqR := [(0, 0)], eqI := [],
    nQ := 5, qMap := #[0, 1, 2, 0, 3, 4], repMap := #[0, 1, 2, 4, 5], prog := mCapR_prog_3 }
private def mCapR_prog_4 : K3Prog :=
  let p0 := SingleRuleK3.K3Prog.seedK3 0 1 2
  let p1 := SingleRuleK3.K3Prog.glueK3 p0 0 1 3
  let p2 := SingleRuleK3.K3Prog.glueK3 p1 0 2 3
  let p3 := SingleRuleK3.K3Prog.forgetVertex p2 2
  p3

private def mCapR_4 : MarkedCapK3Spec :=
  { atomIdx := 0, tau := false, eqR := [(0, 0), (2, 1)], eqI := [],
    nQ := 4, qMap := #[0, 1, 2, 0, 3, 1], repMap := #[0, 1, 2, 4], prog := mCapR_prog_4 }
private def mCapR_prog_5 : K3Prog :=
  let p0 := SingleRuleK3.K3Prog.seedK3 0 1 2
  let p1 := SingleRuleK3.K3Prog.forgetVertex p0 1
  p1

private def mCapR_5 : MarkedCapK3Spec :=
  { atomIdx := 0, tau := false, eqR := [(0, 0), (2, 1)], eqI := [(0, 1)],
    nQ := 3, qMap := #[0, 0, 1, 0, 2, 0], repMap := #[0, 2, 4], prog := mCapR_prog_5 }
private def mCapR_prog_6 : K3Prog :=
  let p0 := SingleRuleK3.K3Prog.seedK3 0 1 2
  let p1 := SingleRuleK3.K3Prog.glueK3 p0 0 2 3
  let p2 := SingleRuleK3.K3Prog.glueK3 p1 1 2 4
  let p3 := SingleRuleK3.K3Prog.glueK3 p2 2 3 4
  let p4 := SingleRuleK3.K3Prog.forgetVertex p3 2
  p4

private def mCapR_6 : MarkedCapK3Spec :=
  { atomIdx := 0, tau := false, eqR := [(2, 1)], eqI := [],
    nQ := 5, qMap := #[0, 1, 2, 3, 4, 1], repMap := #[0, 1, 2, 3, 4], prog := mCapR_prog_6 }
private def mCapR_prog_7 : K3Prog :=
  let p0 := SingleRuleK3.K3Prog.seedK3 0 1 2
  let p1 := SingleRuleK3.K3Prog.glueK3 p0 0 1 3
  let p2 := SingleRuleK3.K3Prog.glueK3 p1 0 2 3
  let p3 := SingleRuleK3.K3Prog.forgetVertex p2 1
  p3

private def mCapR_7 : MarkedCapK3Spec :=
  { atomIdx := 0, tau := false, eqR := [(2, 1)], eqI := [(0, 1)],
    nQ := 4, qMap := #[0, 0, 1, 2, 3, 0], repMap := #[0, 2, 3, 4], prog := mCapR_prog_7 }
private def mCapR_prog_8 : K3Prog :=
  let p0 := SingleRuleK3.K3Prog.seedK3 0 1 2
  let p1 := SingleRuleK3.K3Prog.glueK3 p0 0 2 3
  let p2 := SingleRuleK3.K3Prog.glueK3 p1 0 3 5
  let p3 := SingleRuleK3.K3Prog.glueK3 p2 1 2 4
  let p4 := SingleRuleK3.K3Prog.glueK3 p3 1 4 7
  let p5 := SingleRuleK3.K3Prog.glueK3 p4 1 7 8
  let p6 := SingleRuleK3.K3Prog.glueK3 p5 1 8 9
  let p7 := SingleRuleK3.K3Prog.glueK3 p6 2 3 4
  let p8 := SingleRuleK3.K3Prog.glueK3 p7 3 4 6
  let p9 := SingleRuleK3.K3Prog.glueK3 p8 3 5 6
  let p10 := SingleRuleK3.K3Prog.glueK3 p9 4 6 7
  let p11 := SingleRuleK3.K3Prog.forgetVertex p10 2
  let p12 := SingleRuleK3.K3Prog.forgetVertex p11 3
  let p13 := SingleRuleK3.K3Prog.forgetVertex p12 4
  p13

private def mCapR_8 : MarkedCapK3Spec :=
  { atomIdx := 1, tau := false, eqR := [], eqI := [(1, 3)],
    nQ := 10, qMap := #[0, 1, 2, 1, 3, 4, 5, 6, 7, 8, 9], repMap := #[0, 1, 2, 4, 5, 6, 7, 8, 9, 10], prog := mCapR_prog_8 }
private def mCapR_prog_9 : K3Prog :=
  let p0 := SingleRuleK3.K3Prog.seedK3 0 1 2
  let p1 := SingleRuleK3.K3Prog.glueK3 p0 0 2 5
  let p2 := SingleRuleK3.K3Prog.glueK3 p1 1 2 3
  let p3 := SingleRuleK3.K3Prog.glueK3 p2 1 3 9
  let p4 := SingleRuleK3.K3Prog.glueK3 p3 2 3 4
  let p5 := SingleRuleK3.K3Prog.glueK3 p4 2 4 6
  let p6 := SingleRuleK3.K3Prog.glueK3 p5 2 5 6
  let p7 := SingleRuleK3.K3Prog.glueK3 p6 3 4 7
  let p8 := SingleRuleK3.K3Prog.glueK3 p7 3 7 8
  let p9 := SingleRuleK3.K3Prog.glueK3 p8 3 8 9
  let p10 := SingleRuleK3.K3Prog.glueK3 p9 4 6 7
  let p11 := SingleRuleK3.K3Prog.forgetVertex p10 2
  let p12 := SingleRuleK3.K3Prog.forgetVertex p11 3
  let p13 := SingleRuleK3.K3Prog.forgetVertex p12 4
  p13

private def mCapR_9 : MarkedCapK3Spec :=
  { atomIdx := 1, tau := false, eqR := [], eqI := [(2, 4)],
    nQ := 10, qMap := #[0, 1, 2, 3, 2, 4, 5, 6, 7, 8, 9], repMap := #[0, 1, 2, 3, 5, 6, 7, 8, 9, 10], prog := mCapR_prog_9 }
private def mCapR_prog_10 : K3Prog :=
  let p0 := SingleRuleK3.K3Prog.seedK3 0 1 2
  let p1 := SingleRuleK3.K3Prog.glueK3 p0 0 1 3
  let p2 := SingleRuleK3.K3Prog.glueK3 p1 0 2 8
  let p3 := SingleRuleK3.K3Prog.glueK3 p2 0 3 5
  let p4 := SingleRuleK3.K3Prog.glueK3 p3 1 2 4
  let p5 := SingleRuleK3.K3Prog.glueK3 p4 1 3 4
  let p6 := SingleRuleK3.K3Prog.glueK3 p5 2 4 6
  let p7 := SingleRuleK3.K3Prog.glueK3 p6 2 6 7
  let p8 := SingleRuleK3.K3Prog.glueK3 p7 2 7 8
  let p9 := SingleRuleK3.K3Prog.glueK3 p8 3 4 5
  let p10 := SingleRuleK3.K3Prog.glueK3 p9 4 5 6
  let p11 := SingleRuleK3.K3Prog.forgetVertex p10 1
  let p12 := SingleRuleK3.K3Prog.forgetVertex p11 2
  let p13 := SingleRuleK3.K3Prog.forgetVertex p12 3
  let p14 := SingleRuleK3.K3Prog.forgetVertex p13 4
  p14

private def mCapR_10 : MarkedCapK3Spec :=
  { atomIdx := 1, tau := false, eqR := [(0, 0)], eqI := [(0, 1)],
    nQ := 9, qMap := #[0, 0, 1, 2, 3, 4, 0, 5, 6, 7, 8], repMap := #[0, 2, 3, 4, 5, 7, 8, 9, 10], prog := mCapR_prog_10 }
private def mCapR_prog_11 : K3Prog :=
  let p0 := SingleRuleK3.K3Prog.seedK3 0 1 2
  let p1 := SingleRuleK3.K3Prog.glueK3 p0 0 2 4
  let p2 := SingleRuleK3.K3Prog.glueK3 p1 0 4 6
  let p3 := SingleRuleK3.K3Prog.glueK3 p2 1 2 3
  let p4 := SingleRuleK3.K3Prog.glueK3 p3 1 3 9
  let p5 := SingleRuleK3.K3Prog.glueK3 p4 2 3 5
  let p6 := SingleRuleK3.K3Prog.glueK3 p5 2 4 5
  let p7 := SingleRuleK3.K3Prog.glueK3 p6 3 5 8
  let p8 := SingleRuleK3.K3Prog.glueK3 p7 3 8 9
  let p9 := SingleRuleK3.K3Prog.glueK3 p8 4 5 7
  let p10 := SingleRuleK3.K3Prog.glueK3 p9 4 6 7
  let p11 := SingleRuleK3.K3Prog.glueK3 p10 5 7 8
  let p12 := SingleRuleK3.K3Prog.forgetVertex p11 2
  let p13 := SingleRuleK3.K3Prog.forgetVertex p12 3
  let p14 := SingleRuleK3.K3Prog.forgetVertex p13 4
  let p15 := SingleRuleK3.K3Prog.forgetVertex p14 5
  p15

private def mCapR_11 : MarkedCapK3Spec :=
  { atomIdx := 1, tau := false, eqR := [(4, 1)], eqI := [],
    nQ := 10, qMap := #[0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 1], repMap := #[0, 1, 2, 3, 4, 5, 6, 7, 8, 9], prog := mCapR_prog_11 }
private def mCapR_prog_12 : K3Prog :=
  let p0 := SingleRuleK3.K3Prog.seedK3 0 1 2
  let p1 := SingleRuleK3.K3Prog.glueK3 p0 0 1 3
  let p2 := SingleRuleK3.K3Prog.glueK3 p1 0 2 8
  let p3 := SingleRuleK3.K3Prog.glueK3 p2 0 3 5
  let p4 := SingleRuleK3.K3Prog.glueK3 p3 1 2 4
  let p5 := SingleRuleK3.K3Prog.glueK3 p4 1 3 4
  let p6 := SingleRuleK3.K3Prog.glueK3 p5 2 4 7
  let p7 := SingleRuleK3.K3Prog.glueK3 p6 2 7 8
  let p8 := SingleRuleK3.K3Prog.glueK3 p7 3 4 6
  let p9 := SingleRuleK3.K3Prog.glueK3 p8 3 5 6
  let p10 := SingleRuleK3.K3Prog.glueK3 p9 4 6 7
  let p11 := SingleRuleK3.K3Prog.forgetVertex p10 1
  let p12 := SingleRuleK3.K3Prog.forgetVertex p11 2
  let p13 := SingleRuleK3.K3Prog.forgetVertex p12 3
  let p14 := SingleRuleK3.K3Prog.forgetVertex p13 4
  p14

private def mCapR_12 : MarkedCapK3Spec :=
  { atomIdx := 1, tau := false, eqR := [(4, 1)], eqI := [(0, 1)],
    nQ := 9, qMap := #[0, 0, 1, 2, 3, 4, 5, 6, 7, 8, 0], repMap := #[0, 2, 3, 4, 5, 6, 7, 8, 9], prog := mCapR_prog_12 }
private def mCapR_prog_13 : K3Prog :=
  let p0 := SingleRuleK3.K3Prog.seedK3 0 1 2
  let p1 := SingleRuleK3.K3Prog.glueK3 p0 0 1 3
  let p2 := SingleRuleK3.K3Prog.glueK3 p1 0 2 5
  let p3 := SingleRuleK3.K3Prog.glueK3 p2 0 3 8
  let p4 := SingleRuleK3.K3Prog.glueK3 p3 1 2 4
  let p5 := SingleRuleK3.K3Prog.glueK3 p4 1 3 4
  let p6 := SingleRuleK3.K3Prog.glueK3 p5 2 4 7
  let p7 := SingleRuleK3.K3Prog.glueK3 p6 2 5 6
  let p8 := SingleRuleK3.K3Prog.glueK3 p7 2 6 7
  let p9 := SingleRuleK3.K3Prog.glueK3 p8 3 4 8
  let p10 := SingleRuleK3.K3Prog.glueK3 p9 4 7 8
  let p11 := SingleRuleK3.K3Prog.forgetVertex p10 1
  let p12 := SingleRuleK3.K3Prog.forgetVertex p11 2
  let p13 := SingleRuleK3.K3Prog.forgetVertex p12 3
  let p14 := SingleRuleK3.K3Prog.forgetVertex p13 4
  p14

private def mCapR_13 : MarkedCapK3Spec :=
  { atomIdx := 1, tau := true, eqR := [(4, 0)], eqI := [(0, 1)],
    nQ := 9, qMap := #[0, 0, 1, 2, 3, 4, 5, 6, 7, 8, 0], repMap := #[0, 2, 3, 4, 5, 6, 7, 8, 9], prog := mCapR_prog_13 }
private def mCapR_prog_14 : K3Prog :=
  let p0 := SingleRuleK3.K3Prog.seedK3 0 1 2
  let p1 := SingleRuleK3.K3Prog.glueK3 p0 0 1 3
  let p2 := SingleRuleK3.K3Prog.glueK3 p1 0 2 10
  let p3 := SingleRuleK3.K3Prog.glueK3 p2 0 3 5
  let p4 := SingleRuleK3.K3Prog.glueK3 p3 1 2 4
  let p5 := SingleRuleK3.K3Prog.glueK3 p4 1 3 4
  let p6 := SingleRuleK3.K3Prog.glueK3 p5 2 4 8
  let p7 := SingleRuleK3.K3Prog.glueK3 p6 2 8 9
  let p8 := SingleRuleK3.K3Prog.glueK3 p7 2 9 10
  let p9 := SingleRuleK3.K3Prog.glueK3 p8 3 4 6
  let p10 := SingleRuleK3.K3Prog.glueK3 p9 3 5 6
  let p11 := SingleRuleK3.K3Prog.glueK3 p10 4 6 7
  let p12 := SingleRuleK3.K3Prog.glueK3 p11 4 7 8
  let p13 := SingleRuleK3.K3Prog.forgetVertex p12 1
  let p14 := SingleRuleK3.K3Prog.forgetVertex p13 2
  let p15 := SingleRuleK3.K3Prog.forgetVertex p14 3
  let p16 := SingleRuleK3.K3Prog.forgetVertex p15 4
  p16

private def mCapR_14 : MarkedCapK3Spec :=
  { atomIdx := 2, tau := false, eqR := [], eqI := [(0, 1)],
    nQ := 11, qMap := #[0, 0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10], repMap := #[0, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11], prog := mCapR_prog_14 }
private def mCapR_prog_15 : K3Prog :=
  let p0 := SingleRuleK3.K3Prog.seedK3 0 1 2
  let p1 := SingleRuleK3.K3Prog.glueK3 p0 0 2 5
  let p2 := SingleRuleK3.K3Prog.glueK3 p1 1 2 3
  let p3 := SingleRuleK3.K3Prog.glueK3 p2 1 3 10
  let p4 := SingleRuleK3.K3Prog.glueK3 p3 2 3 4
  let p5 := SingleRuleK3.K3Prog.glueK3 p4 2 4 6
  let p6 := SingleRuleK3.K3Prog.glueK3 p5 2 5 6
  let p7 := SingleRuleK3.K3Prog.glueK3 p6 3 4 8
  let p8 := SingleRuleK3.K3Prog.glueK3 p7 3 8 9
  let p9 := SingleRuleK3.K3Prog.glueK3 p8 3 9 10
  let p10 := SingleRuleK3.K3Prog.glueK3 p9 4 6 7
  let p11 := SingleRuleK3.K3Prog.glueK3 p10 4 7 8
  let p12 := SingleRuleK3.K3Prog.forgetVertex p11 2
  let p13 := SingleRuleK3.K3Prog.forgetVertex p12 3
  let p14 := SingleRuleK3.K3Prog.forgetVertex p13 4
  p14

private def mCapR_15 : MarkedCapK3Spec :=
  { atomIdx := 2, tau := false, eqR := [], eqI := [(2, 4)],
    nQ := 11, qMap := #[0, 1, 2, 3, 2, 4, 5, 6, 7, 8, 9, 10], repMap := #[0, 1, 2, 3, 5, 6, 7, 8, 9, 10, 11], prog := mCapR_prog_15 }
private def mCapR_prog_16 : K3Prog :=
  let p0 := SingleRuleK3.K3Prog.seedK3 0 1 2
  let p1 := SingleRuleK3.K3Prog.glueK3 p0 0 2 4
  let p2 := SingleRuleK3.K3Prog.glueK3 p1 0 4 6
  let p3 := SingleRuleK3.K3Prog.glueK3 p2 1 2 3
  let p4 := SingleRuleK3.K3Prog.glueK3 p3 1 3 10
  let p5 := SingleRuleK3.K3Prog.glueK3 p4 2 3 5
  let p6 := SingleRuleK3.K3Prog.glueK3 p5 2 4 5
  let p7 := SingleRuleK3.K3Prog.glueK3 p6 3 5 9
  let p8 := SingleRuleK3.K3Prog.glueK3 p7 3 9 10
  let p9 := SingleRuleK3.K3Prog.glueK3 p8 4 5 7
  let p10 := SingleRuleK3.K3Prog.glueK3 p9 4 6 7
  let p11 := SingleRuleK3.K3Prog.glueK3 p10 5 7 8
  let p12 := SingleRuleK3.K3Prog.glueK3 p11 5 8 9
  let p13 := SingleRuleK3.K3Prog.forgetVertex p12 2
  let p14 := SingleRuleK3.K3Prog.forgetVertex p13 3
  let p15 := SingleRuleK3.K3Prog.forgetVertex p14 4
  let p16 := SingleRuleK3.K3Prog.forgetVertex p15 5
  p16

private def mCapR_16 : MarkedCapK3Spec :=
  { atomIdx := 2, tau := false, eqR := [(5, 1)], eqI := [],
    nQ := 11, qMap := #[0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 1], repMap := #[0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10], prog := mCapR_prog_16 }
private def mCapR_prog_17 : K3Prog :=
  let p0 := SingleRuleK3.K3Prog.seedK3 0 1 2
  let p1 := SingleRuleK3.K3Prog.glueK3 p0 0 1 3
  let p2 := SingleRuleK3.K3Prog.glueK3 p1 0 2 5
  let p3 := SingleRuleK3.K3Prog.glueK3 p2 0 3 10
  let p4 := SingleRuleK3.K3Prog.glueK3 p3 1 2 4
  let p5 := SingleRuleK3.K3Prog.glueK3 p4 1 3 4
  let p6 := SingleRuleK3.K3Prog.glueK3 p5 2 4 7
  let p7 := SingleRuleK3.K3Prog.glueK3 p6 2 5 6
  let p8 := SingleRuleK3.K3Prog.glueK3 p7 2 6 7
  let p9 := SingleRuleK3.K3Prog.glueK3 p8 3 4 9
  let p10 := SingleRuleK3.K3Prog.glueK3 p9 3 9 10
  let p11 := SingleRuleK3.K3Prog.glueK3 p10 4 7 8
  let p12 := SingleRuleK3.K3Prog.glueK3 p11 4 8 9
  let p13 := SingleRuleK3.K3Prog.forgetVertex p12 1
  let p14 := SingleRuleK3.K3Prog.forgetVertex p13 2
  let p15 := SingleRuleK3.K3Prog.forgetVertex p14 3
  let p16 := SingleRuleK3.K3Prog.forgetVertex p15 4
  p16

private def mCapR_17 : MarkedCapK3Spec :=
  { atomIdx := 2, tau := true, eqR := [], eqI := [(0, 1)],
    nQ := 11, qMap := #[0, 0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10], repMap := #[0, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11], prog := mCapR_prog_17 }
private def mCapR_prog_18 : K3Prog :=
  let p0 := SingleRuleK3.K3Prog.seedK3 0 1 2
  let p1 := SingleRuleK3.K3Prog.glueK3 p0 0 2 7
  let p2 := SingleRuleK3.K3Prog.glueK3 p1 1 2 13
  let p3 := SingleRuleK3.K3Prog.glueK3 p2 2 13 4
  let p4 := SingleRuleK3.K3Prog.glueK3 p3 2 4 3
  let p5 := SingleRuleK3.K3Prog.glueK3 p4 2 3 5
  let p6 := SingleRuleK3.K3Prog.glueK3 p5 2 5 8
  let p7 := SingleRuleK3.K3Prog.glueK3 p6 2 7 8
  let p8 := SingleRuleK3.K3Prog.glueK3 p7 3 4 6
  let p9 := SingleRuleK3.K3Prog.glueK3 p8 3 5 6
  let p10 := SingleRuleK3.K3Prog.glueK3 p9 4 6 11
  let p11 := SingleRuleK3.K3Prog.glueK3 p10 4 11 12
  let p12 := SingleRuleK3.K3Prog.glueK3 p11 4 12 13
  let p13 := SingleRuleK3.K3Prog.glueK3 p12 5 6 9
  let p14 := SingleRuleK3.K3Prog.glueK3 p13 5 8 9
  let p15 := SingleRuleK3.K3Prog.glueK3 p14 6 9 10
  let p16 := SingleRuleK3.K3Prog.glueK3 p15 6 10 11
  let p17 := SingleRuleK3.K3Prog.forgetVertex p16 2
  let p18 := SingleRuleK3.K3Prog.forgetVertex p17 3
  let p19 := SingleRuleK3.K3Prog.forgetVertex p18 4
  let p20 := SingleRuleK3.K3Prog.forgetVertex p19 5
  let p21 := SingleRuleK3.K3Prog.forgetVertex p20 6
  p21

private def mCapR_18 : MarkedCapK3Spec :=
  { atomIdx := 3, tau := false, eqR := [], eqI := [(2, 3)],
    nQ := 14, qMap := #[0, 1, 2, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13], repMap := #[0, 1, 2, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14], prog := mCapR_prog_18 }
private def mCapR_prog_19 : K3Prog :=
  let p0 := SingleRuleK3.K3Prog.seedK3 0 1 2
  let p1 := SingleRuleK3.K3Prog.glueK3 p0 0 2 3
  let p2 := SingleRuleK3.K3Prog.glueK3 p1 0 3 8
  let p3 := SingleRuleK3.K3Prog.glueK3 p2 1 2 5
  let p4 := SingleRuleK3.K3Prog.glueK3 p3 1 5 12
  let p5 := SingleRuleK3.K3Prog.glueK3 p4 2 3 4
  let p6 := SingleRuleK3.K3Prog.glueK3 p5 2 4 5
  let p7 := SingleRuleK3.K3Prog.glueK3 p6 3 4 6
  let p8 := SingleRuleK3.K3Prog.glueK3 p7 3 6 8
  let p9 := SingleRuleK3.K3Prog.glueK3 p8 4 5 7
  let p10 := SingleRuleK3.K3Prog.glueK3 p9 4 6 7
  let p11 := SingleRuleK3.K3Prog.glueK3 p10 5 7 11
  let p12 := SingleRuleK3.K3Prog.glueK3 p11 5 11 12
  let p13 := SingleRuleK3.K3Prog.glueK3 p12 6 7 9
  let p14 := SingleRuleK3.K3Prog.glueK3 p13 6 8 9
  let p15 := SingleRuleK3.K3Prog.glueK3 p14 7 9 10
  let p16 := SingleRuleK3.K3Prog.glueK3 p15 7 10 11
  let p17 := SingleRuleK3.K3Prog.forgetVertex p16 2
  let p18 := SingleRuleK3.K3Prog.forgetVertex p17 3
  let p19 := SingleRuleK3.K3Prog.forgetVertex p18 4
  let p20 := SingleRuleK3.K3Prog.forgetVertex p19 5
  let p21 := SingleRuleK3.K3Prog.forgetVertex p20 6
  let p22 := SingleRuleK3.K3Prog.forgetVertex p21 7
  p22

private def mCapR_19 : MarkedCapK3Spec :=
  { atomIdx := 3, tau := false, eqR := [(0, 0), (6, 1)], eqI := [],
    nQ := 13, qMap := #[0, 1, 2, 3, 4, 5, 6, 7, 0, 8, 9, 10, 11, 12, 1], repMap := #[0, 1, 2, 3, 4, 5, 6, 7, 9, 10, 11, 12, 13], prog := mCapR_prog_19 }
private def mCapR_prog_20 : K3Prog :=
  let p0 := SingleRuleK3.K3Prog.seedK3 0 1 2
  let p1 := SingleRuleK3.K3Prog.glueK3 p0 0 2 6
  let p2 := SingleRuleK3.K3Prog.glueK3 p1 1 2 3
  let p3 := SingleRuleK3.K3Prog.glueK3 p2 1 3 13
  let p4 := SingleRuleK3.K3Prog.glueK3 p3 2 3 5
  let p5 := SingleRuleK3.K3Prog.glueK3 p4 2 5 4
  let p6 := SingleRuleK3.K3Prog.glueK3 p5 2 4 7
  let p7 := SingleRuleK3.K3Prog.glueK3 p6 2 6 7
  let p8 := SingleRuleK3.K3Prog.glueK3 p7 3 5 11
  let p9 := SingleRuleK3.K3Prog.glueK3 p8 3 11 12
  let p10 := SingleRuleK3.K3Prog.glueK3 p9 3 12 13
  let p11 := SingleRuleK3.K3Prog.glueK3 p10 4 5 9
  let p12 := SingleRuleK3.K3Prog.glueK3 p11 4 7 8
  let p13 := SingleRuleK3.K3Prog.glueK3 p12 4 8 9
  let p14 := SingleRuleK3.K3Prog.glueK3 p13 5 9 10
  let p15 := SingleRuleK3.K3Prog.glueK3 p14 5 10 11
  let p16 := SingleRuleK3.K3Prog.forgetVertex p15 2
  let p17 := SingleRuleK3.K3Prog.forgetVertex p16 3
  let p18 := SingleRuleK3.K3Prog.forgetVertex p17 4
  let p19 := SingleRuleK3.K3Prog.forgetVertex p18 5
  p19

private def mCapR_20 : MarkedCapK3Spec :=
  { atomIdx := 4, tau := false, eqR := [], eqI := [(2, 4)],
    nQ := 14, qMap := #[0, 1, 2, 3, 2, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13], repMap := #[0, 1, 2, 3, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14], prog := mCapR_prog_20 }
private def mCapR_prog_21 : K3Prog :=
  let p0 := SingleRuleK3.K3Prog.seedK3 0 1 2
  let p1 := SingleRuleK3.K3Prog.glueK3 p0 0 2 5
  let p2 := SingleRuleK3.K3Prog.glueK3 p1 0 5 4
  let p3 := SingleRuleK3.K3Prog.glueK3 p2 0 4 3
  let p4 := SingleRuleK3.K3Prog.glueK3 p3 0 3 13
  let p5 := SingleRuleK3.K3Prog.glueK3 p4 1 2 6
  let p6 := SingleRuleK3.K3Prog.glueK3 p5 2 5 8
  let p7 := SingleRuleK3.K3Prog.glueK3 p6 2 6 7
  let p8 := SingleRuleK3.K3Prog.glueK3 p7 2 7 8
  let p9 := SingleRuleK3.K3Prog.glueK3 p8 3 4 12
  let p10 := SingleRuleK3.K3Prog.glueK3 p9 3 12 13
  let p11 := SingleRuleK3.K3Prog.glueK3 p10 4 5 10
  let p12 := SingleRuleK3.K3Prog.glueK3 p11 4 10 11
  let p13 := SingleRuleK3.K3Prog.glueK3 p12 4 11 12
  let p14 := SingleRuleK3.K3Prog.glueK3 p13 5 8 9
  let p15 := SingleRuleK3.K3Prog.glueK3 p14 5 9 10
  let p16 := SingleRuleK3.K3Prog.forgetVertex p15 2
  let p17 := SingleRuleK3.K3Prog.forgetVertex p16 3
  let p18 := SingleRuleK3.K3Prog.forgetVertex p17 4
  let p19 := SingleRuleK3.K3Prog.forgetVertex p18 5
  p19

private def mCapR_21 : MarkedCapK3Spec :=
  { atomIdx := 4, tau := true, eqR := [], eqI := [(0, 2)],
    nQ := 14, qMap := #[0, 1, 0, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13], repMap := #[0, 1, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14], prog := mCapR_prog_21 }
private def mCapR_prog_22 : K3Prog :=
  let p0 := SingleRuleK3.K3Prog.seedK3 0 1 2
  let p1 := spokeGadgetFlex p0 2 0 2 3 1000
  let p2 := SingleRuleK3.K3Prog.glueK3 p1 2 3 4
  let p3 := SingleRuleK3.K3Prog.glueK3 p2 2 3 6
  let p4 := SingleRuleK3.K3Prog.glueK3 p3 2 4 5
  let p5 := SingleRuleK3.K3Prog.glueK3 p4 2 4 6
  let p6 := SingleRuleK3.K3Prog.glueK3 p5 2 4 8
  let p7 := SingleRuleK3.K3Prog.glueK3 p6 2 5 8
  let p8 := spokeGadgetFlex p7 4 2 4 7 1001
  let p9 := SingleRuleK3.K3Prog.forgetVertex p8 3
  let p10 := SingleRuleK3.K3Prog.forgetVertex p9 5
  p10

private def mCapR_22 : MarkedCapK3Spec :=
  { atomIdx := 5, tau := false, eqR := [(0, 2), (6, 2), (2, 4), (4, 4)], eqI := [],
    nQ := 9, qMap := #[0, 1, 2, 3, 4, 5, 2, 6, 4, 7, 4, 8, 2], repMap := #[0, 1, 2, 3, 4, 5, 7, 9, 11], prog := mCapR_prog_22 }
private def mCapR_prog_23 : K3Prog :=
  let p0 := SingleRuleK3.K3Prog.seedK3 0 1 2
  let p1 := SingleRuleK3.K3Prog.glueK3 p0 0 2 3
  let p2 := SingleRuleK3.K3Prog.glueK3 p1 0 3 7
  let p3 := SingleRuleK3.K3Prog.glueK3 p2 1 2 6
  let p4 := SingleRuleK3.K3Prog.glueK3 p3 1 6 11
  let p5 := SingleRuleK3.K3Prog.glueK3 p4 2 3 4
  let p6 := SingleRuleK3.K3Prog.glueK3 p5 2 4 5
  let p7 := SingleRuleK3.K3Prog.glueK3 p6 2 5 6
  let p8 := SingleRuleK3.K3Prog.glueK3 p7 3 4 8
  let p9 := SingleRuleK3.K3Prog.glueK3 p8 3 7 8
  let p10 := SingleRuleK3.K3Prog.glueK3 p9 4 5 9
  let p11 := SingleRuleK3.K3Prog.glueK3 p10 4 8 9
  let p12 := SingleRuleK3.K3Prog.glueK3 p11 5 6 10
  let p13 := SingleRuleK3.K3Prog.glueK3 p12 5 9 10
  let p14 := SingleRuleK3.K3Prog.glueK3 p13 6 10 11
  let p15 := SingleRuleK3.K3Prog.forgetVertex p14 2
  let p16 := SingleRuleK3.K3Prog.forgetVertex p15 3
  let p17 := SingleRuleK3.K3Prog.forgetVertex p16 4
  let p18 := SingleRuleK3.K3Prog.forgetVertex p17 5
  let p19 := SingleRuleK3.K3Prog.forgetVertex p18 6
  p19

private def mCapR_23 : MarkedCapK3Spec :=
  { atomIdx := 6, tau := false, eqR := [(0, 0), (6, 1)], eqI := [],
    nQ := 12, qMap := #[0, 1, 2, 3, 4, 5, 6, 0, 7, 8, 9, 10, 11, 1], repMap := #[0, 1, 2, 3, 4, 5, 6, 8, 9, 10, 11, 12], prog := mCapR_prog_23 }
private def mCapR_prog_24 : K3Prog :=
  let p0 := SingleRuleK3.K3Prog.seedK3 0 1 2
  let p1 := SingleRuleK3.K3Prog.glueK3 p0 0 2 6
  let p2 := SingleRuleK3.K3Prog.glueK3 p1 1 2 3
  let p3 := SingleRuleK3.K3Prog.glueK3 p2 1 3 12
  let p4 := SingleRuleK3.K3Prog.glueK3 p3 2 3 5
  let p5 := SingleRuleK3.K3Prog.glueK3 p4 2 5 4
  let p6 := SingleRuleK3.K3Prog.glueK3 p5 2 4 7
  let p7 := SingleRuleK3.K3Prog.glueK3 p6 2 6 7
  let p8 := SingleRuleK3.K3Prog.glueK3 p7 3 5 10
  let p9 := SingleRuleK3.K3Prog.glueK3 p8 3 10 11
  let p10 := SingleRuleK3.K3Prog.glueK3 p9 3 11 12
  let p11 := SingleRuleK3.K3Prog.glueK3 p10 4 5 8
  let p12 := SingleRuleK3.K3Prog.glueK3 p11 4 7 8
  let p13 := SingleRuleK3.K3Prog.glueK3 p12 5 8 9
  let p14 := SingleRuleK3.K3Prog.glueK3 p13 5 9 10
  let p15 := SingleRuleK3.K3Prog.forgetVertex p14 2
  let p16 := SingleRuleK3.K3Prog.forgetVertex p15 3
  let p17 := SingleRuleK3.K3Prog.forgetVertex p16 4
  let p18 := SingleRuleK3.K3Prog.forgetVertex p17 5
  p18

private def mCapR_24 : MarkedCapK3Spec :=
  { atomIdx := 7, tau := false, eqR := [], eqI := [(2, 4)],
    nQ := 13, qMap := #[0, 1, 2, 3, 2, 4, 5, 6, 7, 8, 9, 10, 11, 12], repMap := #[0, 1, 2, 3, 5, 6, 7, 8, 9, 10, 11, 12, 13], prog := mCapR_prog_24 }
private def mCapR_prog_25 : K3Prog :=
  let p0 := SingleRuleK3.K3Prog.seedK3 0 1 2
  let p1 := SingleRuleK3.K3Prog.glueK3 p0 0 2 3
  let p2 := SingleRuleK3.K3Prog.glueK3 p1 0 3 6
  let p3 := SingleRuleK3.K3Prog.glueK3 p2 1 2 5
  let p4 := SingleRuleK3.K3Prog.glueK3 p3 1 5 9
  let p5 := SingleRuleK3.K3Prog.glueK3 p4 2 3 4
  let p6 := SingleRuleK3.K3Prog.glueK3 p5 2 4 5
  let p7 := SingleRuleK3.K3Prog.glueK3 p6 3 4 7
  let p8 := SingleRuleK3.K3Prog.glueK3 p7 3 6 7
  let p9 := SingleRuleK3.K3Prog.glueK3 p8 4 5 8
  let p10 := SingleRuleK3.K3Prog.glueK3 p9 4 7 8
  let p11 := SingleRuleK3.K3Prog.glueK3 p10 5 8 9
  let p12 := SingleRuleK3.K3Prog.forgetVertex p11 2
  let p13 := SingleRuleK3.K3Prog.forgetVertex p12 3
  let p14 := SingleRuleK3.K3Prog.forgetVertex p13 4
  let p15 := SingleRuleK3.K3Prog.forgetVertex p14 5
  p15

private def mCapR_25 : MarkedCapK3Spec :=
  { atomIdx := 8, tau := false, eqR := [(0, 0), (5, 1)], eqI := [],
    nQ := 10, qMap := #[0, 1, 2, 3, 4, 5, 0, 6, 7, 8, 9, 1], repMap := #[0, 1, 2, 3, 4, 5, 7, 8, 9, 10], prog := mCapR_prog_25 }
private def mCapR_prog_26 : K3Prog :=
  let p0 := SingleRuleK3.K3Prog.seedK3 0 1 2
  let p1 := SingleRuleK3.K3Prog.glueK3 p0 0 2 3
  let p2 := SingleRuleK3.K3Prog.glueK3 p1 0 3 8
  let p3 := SingleRuleK3.K3Prog.glueK3 p2 1 2 5
  let p4 := SingleRuleK3.K3Prog.glueK3 p3 1 5 12
  let p5 := SingleRuleK3.K3Prog.glueK3 p4 2 3 4
  let p6 := SingleRuleK3.K3Prog.glueK3 p5 2 4 5
  let p7 := SingleRuleK3.K3Prog.glueK3 p6 3 4 6
  let p8 := SingleRuleK3.K3Prog.glueK3 p7 3 6 9
  let p9 := SingleRuleK3.K3Prog.glueK3 p8 3 8 9
  let p10 := SingleRuleK3.K3Prog.glueK3 p9 4 5 7
  let p11 := SingleRuleK3.K3Prog.glueK3 p10 4 6 7
  let p12 := SingleRuleK3.K3Prog.glueK3 p11 5 7 11
  let p13 := SingleRuleK3.K3Prog.glueK3 p12 5 11 12
  let p14 := SingleRuleK3.K3Prog.glueK3 p13 6 7 10
  let p15 := SingleRuleK3.K3Prog.glueK3 p14 6 9 10
  let p16 := SingleRuleK3.K3Prog.glueK3 p15 7 10 11
  let p17 := SingleRuleK3.K3Prog.forgetVertex p16 2
  let p18 := SingleRuleK3.K3Prog.forgetVertex p17 3
  let p19 := SingleRuleK3.K3Prog.forgetVertex p18 4
  let p20 := SingleRuleK3.K3Prog.forgetVertex p19 5
  let p21 := SingleRuleK3.K3Prog.forgetVertex p20 6
  let p22 := SingleRuleK3.K3Prog.forgetVertex p21 7
  p22

private def mCapR_26 : MarkedCapK3Spec :=
  { atomIdx := 9, tau := false, eqR := [(0, 0), (6, 1)], eqI := [],
    nQ := 13, qMap := #[0, 1, 2, 3, 4, 5, 6, 7, 0, 8, 9, 10, 11, 12, 1], repMap := #[0, 1, 2, 3, 4, 5, 6, 7, 9, 10, 11, 12, 13], prog := mCapR_prog_26 }
private def mCapR_prog_27 : K3Prog :=
  let p0 := SingleRuleK3.K3Prog.seedK3 0 1 2
  let p1 := SingleRuleK3.K3Prog.glueK3 p0 0 2 6
  let p2 := SingleRuleK3.K3Prog.glueK3 p1 1 2 13
  let p3 := SingleRuleK3.K3Prog.glueK3 p2 2 13 5
  let p4 := SingleRuleK3.K3Prog.glueK3 p3 2 5 4
  let p5 := SingleRuleK3.K3Prog.glueK3 p4 2 4 3
  let p6 := SingleRuleK3.K3Prog.glueK3 p5 2 3 8
  let p7 := SingleRuleK3.K3Prog.glueK3 p6 2 6 7
  let p8 := SingleRuleK3.K3Prog.glueK3 p7 2 7 8
  let p9 := SingleRuleK3.K3Prog.glueK3 p8 3 4 9
  let p10 := SingleRuleK3.K3Prog.glueK3 p9 3 8 9
  let p11 := SingleRuleK3.K3Prog.glueK3 p10 4 5 11
  let p12 := SingleRuleK3.K3Prog.glueK3 p11 4 9 10
  let p13 := SingleRuleK3.K3Prog.glueK3 p12 4 10 11
  let p14 := SingleRuleK3.K3Prog.glueK3 p13 5 11 12
  let p15 := SingleRuleK3.K3Prog.glueK3 p14 5 12 13
  let p16 := SingleRuleK3.K3Prog.forgetVertex p15 2
  let p17 := SingleRuleK3.K3Prog.forgetVertex p16 3
  let p18 := SingleRuleK3.K3Prog.forgetVertex p17 4
  let p19 := SingleRuleK3.K3Prog.forgetVertex p18 5
  p19

private def mCapR_27 : MarkedCapK3Spec :=
  { atomIdx := 10, tau := false, eqR := [], eqI := [(2, 3)],
    nQ := 14, qMap := #[0, 1, 2, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13], repMap := #[0, 1, 2, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14], prog := mCapR_prog_27 }
private def mCapR_prog_28 : K3Prog :=
  let p0 := SingleRuleK3.K3Prog.seedK3 0 1 2
  let p1 := SingleRuleK3.K3Prog.glueK3 p0 0 2 13
  let p2 := SingleRuleK3.K3Prog.glueK3 p1 1 2 6
  let p3 := SingleRuleK3.K3Prog.glueK3 p2 2 6 5
  let p4 := SingleRuleK3.K3Prog.glueK3 p3 2 5 4
  let p5 := SingleRuleK3.K3Prog.glueK3 p4 2 4 3
  let p6 := SingleRuleK3.K3Prog.glueK3 p5 2 3 11
  let p7 := SingleRuleK3.K3Prog.glueK3 p6 2 11 12
  let p8 := SingleRuleK3.K3Prog.glueK3 p7 2 12 13
  let p9 := SingleRuleK3.K3Prog.glueK3 p8 3 4 10
  let p10 := SingleRuleK3.K3Prog.glueK3 p9 3 10 11
  let p11 := SingleRuleK3.K3Prog.glueK3 p10 4 5 8
  let p12 := SingleRuleK3.K3Prog.glueK3 p11 4 8 9
  let p13 := SingleRuleK3.K3Prog.glueK3 p12 4 9 10
  let p14 := SingleRuleK3.K3Prog.glueK3 p13 5 6 7
  let p15 := SingleRuleK3.K3Prog.glueK3 p14 5 7 8
  let p16 := SingleRuleK3.K3Prog.forgetVertex p15 2
  let p17 := SingleRuleK3.K3Prog.forgetVertex p16 3
  let p18 := SingleRuleK3.K3Prog.forgetVertex p17 4
  let p19 := SingleRuleK3.K3Prog.forgetVertex p18 5
  p19

private def mCapR_28 : MarkedCapK3Spec :=
  { atomIdx := 10, tau := true, eqR := [], eqI := [(2, 3)],
    nQ := 14, qMap := #[0, 1, 2, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13], repMap := #[0, 1, 2, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14], prog := mCapR_prog_28 }
private def mCapR_prog_29 : K3Prog :=
  let p0 := SingleRuleK3.K3Prog.seedK3 0 1 2
  let p1 := SingleRuleK3.K3Prog.glueK3 p0 0 2 4
  let p2 := SingleRuleK3.K3Prog.glueK3 p1 0 4 5
  let p3 := SingleRuleK3.K3Prog.glueK3 p2 1 2 3
  let p4 := SingleRuleK3.K3Prog.glueK3 p3 1 3 10
  let p5 := SingleRuleK3.K3Prog.glueK3 p4 2 3 8
  let p6 := SingleRuleK3.K3Prog.glueK3 p5 2 4 7
  let p7 := SingleRuleK3.K3Prog.glueK3 p6 2 7 8
  let p8 := SingleRuleK3.K3Prog.glueK3 p7 3 8 9
  let p9 := SingleRuleK3.K3Prog.glueK3 p8 3 9 10
  let p10 := SingleRuleK3.K3Prog.glueK3 p9 4 5 6
  let p11 := SingleRuleK3.K3Prog.glueK3 p10 4 6 7
  let p12 := SingleRuleK3.K3Prog.forgetVertex p11 2
  let p13 := SingleRuleK3.K3Prog.forgetVertex p12 3
  let p14 := SingleRuleK3.K3Prog.forgetVertex p13 4
  p14

private def mCapR_29 : MarkedCapK3Spec :=
  { atomIdx := 11, tau := false, eqR := [], eqI := [(2, 5)],
    nQ := 11, qMap := #[0, 1, 2, 3, 4, 2, 5, 6, 7, 8, 9, 10], repMap := #[0, 1, 2, 3, 4, 6, 7, 8, 9, 10, 11], prog := mCapR_prog_29 }
private def mCapR_prog_30 : K3Prog :=
  let p0 := SingleRuleK3.K3Prog.seedK3 0 1 2
  let p1 := SingleRuleK3.K3Prog.glueK3 p0 0 2 11
  let p2 := SingleRuleK3.K3Prog.glueK3 p1 0 11 5
  let p3 := SingleRuleK3.K3Prog.glueK3 p2 0 5 4
  let p4 := SingleRuleK3.K3Prog.glueK3 p3 0 4 3
  let p5 := SingleRuleK3.K3Prog.glueK3 p4 0 3 6
  let p6 := SingleRuleK3.K3Prog.glueK3 p5 1 2 13
  let p7 := SingleRuleK3.K3Prog.glueK3 p6 2 11 12
  let p8 := SingleRuleK3.K3Prog.glueK3 p7 2 12 13
  let p9 := SingleRuleK3.K3Prog.glueK3 p8 3 4 8
  let p10 := SingleRuleK3.K3Prog.glueK3 p9 3 6 7
  let p11 := SingleRuleK3.K3Prog.glueK3 p10 3 7 8
  let p12 := SingleRuleK3.K3Prog.glueK3 p11 4 5 9
  let p13 := SingleRuleK3.K3Prog.glueK3 p12 4 8 9
  let p14 := SingleRuleK3.K3Prog.glueK3 p13 5 9 10
  let p15 := SingleRuleK3.K3Prog.glueK3 p14 5 10 11
  let p16 := SingleRuleK3.K3Prog.forgetVertex p15 2
  let p17 := SingleRuleK3.K3Prog.forgetVertex p16 3
  let p18 := SingleRuleK3.K3Prog.forgetVertex p17 4
  let p19 := SingleRuleK3.K3Prog.forgetVertex p18 5
  p19

private def mCapR_30 : MarkedCapK3Spec :=
  { atomIdx := 12, tau := false, eqR := [], eqI := [(0, 2)],
    nQ := 14, qMap := #[0, 1, 0, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13], repMap := #[0, 1, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14], prog := mCapR_prog_30 }
private def mCapR_prog_31 : K3Prog :=
  let p0 := SingleRuleK3.K3Prog.seedK3 0 1 2
  let p1 := SingleRuleK3.K3Prog.glueK3 p0 0 2 6
  let p2 := SingleRuleK3.K3Prog.glueK3 p1 1 2 3
  let p3 := SingleRuleK3.K3Prog.glueK3 p2 1 3 13
  let p4 := SingleRuleK3.K3Prog.glueK3 p3 2 3 11
  let p5 := SingleRuleK3.K3Prog.glueK3 p4 2 11 5
  let p6 := SingleRuleK3.K3Prog.glueK3 p5 2 5 4
  let p7 := SingleRuleK3.K3Prog.glueK3 p6 2 4 8
  let p8 := SingleRuleK3.K3Prog.glueK3 p7 2 6 7
  let p9 := SingleRuleK3.K3Prog.glueK3 p8 2 7 8
  let p10 := SingleRuleK3.K3Prog.glueK3 p9 3 11 12
  let p11 := SingleRuleK3.K3Prog.glueK3 p10 3 12 13
  let p12 := SingleRuleK3.K3Prog.glueK3 p11 4 5 9
  let p13 := SingleRuleK3.K3Prog.glueK3 p12 4 8 9
  let p14 := SingleRuleK3.K3Prog.glueK3 p13 5 9 10
  let p15 := SingleRuleK3.K3Prog.glueK3 p14 5 10 11
  let p16 := SingleRuleK3.K3Prog.forgetVertex p15 2
  let p17 := SingleRuleK3.K3Prog.forgetVertex p16 3
  let p18 := SingleRuleK3.K3Prog.forgetVertex p17 4
  let p19 := SingleRuleK3.K3Prog.forgetVertex p18 5
  p19

private def mCapR_31 : MarkedCapK3Spec :=
  { atomIdx := 12, tau := false, eqR := [], eqI := [(2, 4)],
    nQ := 14, qMap := #[0, 1, 2, 3, 2, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13], repMap := #[0, 1, 2, 3, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14], prog := mCapR_prog_31 }
private def mCapR_prog_32 : K3Prog :=
  let p0 := SingleRuleK3.K3Prog.seedK3 0 1 2
  let p1 := SingleRuleK3.K3Prog.glueK3 p0 0 2 5
  let p2 := SingleRuleK3.K3Prog.glueK3 p1 0 5 4
  let p3 := SingleRuleK3.K3Prog.glueK3 p2 0 4 3
  let p4 := SingleRuleK3.K3Prog.glueK3 p3 0 3 7
  let p5 := SingleRuleK3.K3Prog.glueK3 p4 1 2 13
  let p6 := SingleRuleK3.K3Prog.glueK3 p5 2 5 11
  let p7 := SingleRuleK3.K3Prog.glueK3 p6 2 11 12
  let p8 := SingleRuleK3.K3Prog.glueK3 p7 2 12 13
  let p9 := SingleRuleK3.K3Prog.glueK3 p8 3 4 6
  let p10 := SingleRuleK3.K3Prog.glueK3 p9 3 6 9
  let p11 := SingleRuleK3.K3Prog.glueK3 p10 3 7 8
  let p12 := SingleRuleK3.K3Prog.glueK3 p11 3 8 9
  let p13 := SingleRuleK3.K3Prog.glueK3 p12 4 5 6
  let p14 := SingleRuleK3.K3Prog.glueK3 p13 5 6 11
  let p15 := SingleRuleK3.K3Prog.glueK3 p14 6 9 10
  let p16 := SingleRuleK3.K3Prog.glueK3 p15 6 10 11
  let p17 := SingleRuleK3.K3Prog.forgetVertex p16 2
  let p18 := SingleRuleK3.K3Prog.forgetVertex p17 3
  let p19 := SingleRuleK3.K3Prog.forgetVertex p18 4
  let p20 := SingleRuleK3.K3Prog.forgetVertex p19 5
  let p21 := SingleRuleK3.K3Prog.forgetVertex p20 6
  p21

private def mCapR_32 : MarkedCapK3Spec :=
  { atomIdx := 19, tau := false, eqR := [], eqI := [(0, 2)],
    nQ := 14, qMap := #[0, 1, 0, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13], repMap := #[0, 1, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14], prog := mCapR_prog_32 }
private def mCapR_prog_33 : K3Prog :=
  let p0 := SingleRuleK3.K3Prog.seedK3 0 1 2
  let p1 := SingleRuleK3.K3Prog.glueK3 p0 1 2 3
  let p2 := SingleRuleK3.K3Prog.glueK3 p1 1 3 11
  let p3 := SingleRuleK3.K3Prog.glueK3 p2 2 3 10
  let p4 := SingleRuleK3.K3Prog.glueK3 p3 3 10 11
  let p5 := spokeGadgetFlex p4 2 0 2 4 1000
  let p6 := SingleRuleK3.K3Prog.glueK3 p5 2 4 5
  let p7 := SingleRuleK3.K3Prog.glueK3 p6 2 4 7
  let p8 := SingleRuleK3.K3Prog.glueK3 p7 2 5 6
  let p9 := SingleRuleK3.K3Prog.glueK3 p8 2 5 7
  let p10 := SingleRuleK3.K3Prog.glueK3 p9 2 5 9
  let p11 := SingleRuleK3.K3Prog.glueK3 p10 2 6 9
  let p12 := spokeGadgetFlex p11 5 2 5 8 1001
  let p13 := SingleRuleK3.K3Prog.forgetVertex p12 3
  let p14 := SingleRuleK3.K3Prog.forgetVertex p13 4
  let p15 := SingleRuleK3.K3Prog.forgetVertex p14 6
  p15

private def mCapR_33 : MarkedCapK3Spec :=
  { atomIdx := 21, tau := false, eqR := [(0, 2), (6, 2), (2, 5), (4, 5)], eqI := [],
    nQ := 12, qMap := #[0, 1, 2, 3, 4, 5, 6, 2, 7, 5, 8, 5, 9, 2, 10, 11], repMap := #[0, 1, 2, 3, 4, 5, 6, 8, 10, 12, 14, 15], prog := mCapR_prog_33 }
private def mCapR_prog_34 : K3Prog :=
  let p0 := SingleRuleK3.K3Prog.seedK3 0 1 2
  let p1 := SingleRuleK3.K3Prog.glueK3 p0 0 2 8
  let p2 := SingleRuleK3.K3Prog.glueK3 p1 1 2 16
  let p3 := SingleRuleK3.K3Prog.glueK3 p2 2 8 3
  let p4 := SingleRuleK3.K3Prog.glueK3 p3 2 3 6
  let p5 := SingleRuleK3.K3Prog.glueK3 p4 2 16 5
  let p6 := SingleRuleK3.K3Prog.glueK3 p5 2 5 4
  let p7 := SingleRuleK3.K3Prog.glueK3 p6 2 4 7
  let p8 := SingleRuleK3.K3Prog.glueK3 p7 2 6 7
  let p9 := SingleRuleK3.K3Prog.glueK3 p8 3 6 9
  let p10 := SingleRuleK3.K3Prog.glueK3 p9 3 8 9
  let p11 := SingleRuleK3.K3Prog.glueK3 p10 4 5 14
  let p12 := SingleRuleK3.K3Prog.glueK3 p11 4 7 12
  let p13 := SingleRuleK3.K3Prog.glueK3 p12 4 12 13
  let p14 := SingleRuleK3.K3Prog.glueK3 p13 4 13 14
  let p15 := SingleRuleK3.K3Prog.glueK3 p14 5 14 15
  let p16 := SingleRuleK3.K3Prog.glueK3 p15 5 15 16
  let p17 := SingleRuleK3.K3Prog.glueK3 p16 6 7 10
  let p18 := SingleRuleK3.K3Prog.glueK3 p17 6 9 10
  let p19 := SingleRuleK3.K3Prog.glueK3 p18 7 10 11
  let p20 := SingleRuleK3.K3Prog.glueK3 p19 7 11 12
  let p21 := SingleRuleK3.K3Prog.forgetVertex p20 2
  let p22 := SingleRuleK3.K3Prog.forgetVertex p21 3
  let p23 := SingleRuleK3.K3Prog.forgetVertex p22 4
  let p24 := SingleRuleK3.K3Prog.forgetVertex p23 5
  let p25 := SingleRuleK3.K3Prog.forgetVertex p24 6
  let p26 := SingleRuleK3.K3Prog.forgetVertex p25 7
  p26

private def mCapR_34 : MarkedCapK3Spec :=
  { atomIdx := 22, tau := false, eqR := [], eqI := [(2, 4)],
    nQ := 17, qMap := #[0, 1, 2, 3, 2, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16], repMap := #[0, 1, 2, 3, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17], prog := mCapR_prog_34 }
private def mCapR_prog_35 : K3Prog :=
  let p0 := SingleRuleK3.K3Prog.seedK3 0 1 2
  let p1 := SingleRuleK3.K3Prog.glueK3 p0 0 2 8
  let p2 := SingleRuleK3.K3Prog.glueK3 p1 1 2 16
  let p3 := SingleRuleK3.K3Prog.glueK3 p2 2 8 3
  let p4 := SingleRuleK3.K3Prog.glueK3 p3 2 3 4
  let p5 := SingleRuleK3.K3Prog.glueK3 p4 2 4 6
  let p6 := SingleRuleK3.K3Prog.glueK3 p5 2 16 5
  let p7 := SingleRuleK3.K3Prog.glueK3 p6 2 5 7
  let p8 := SingleRuleK3.K3Prog.glueK3 p7 2 6 7
  let p9 := SingleRuleK3.K3Prog.glueK3 p8 3 4 10
  let p10 := SingleRuleK3.K3Prog.glueK3 p9 3 8 9
  let p11 := SingleRuleK3.K3Prog.glueK3 p10 3 9 10
  let p12 := SingleRuleK3.K3Prog.glueK3 p11 4 6 12
  let p13 := SingleRuleK3.K3Prog.glueK3 p12 4 10 11
  let p14 := SingleRuleK3.K3Prog.glueK3 p13 4 11 12
  let p15 := SingleRuleK3.K3Prog.glueK3 p14 5 7 14
  let p16 := SingleRuleK3.K3Prog.glueK3 p15 5 14 15
  let p17 := SingleRuleK3.K3Prog.glueK3 p16 5 15 16
  let p18 := SingleRuleK3.K3Prog.glueK3 p17 6 7 13
  let p19 := SingleRuleK3.K3Prog.glueK3 p18 6 12 13
  let p20 := SingleRuleK3.K3Prog.glueK3 p19 7 13 14
  let p21 := SingleRuleK3.K3Prog.forgetVertex p20 2
  let p22 := SingleRuleK3.K3Prog.forgetVertex p21 3
  let p23 := SingleRuleK3.K3Prog.forgetVertex p22 4
  let p24 := SingleRuleK3.K3Prog.forgetVertex p23 5
  let p25 := SingleRuleK3.K3Prog.forgetVertex p24 6
  let p26 := SingleRuleK3.K3Prog.forgetVertex p25 7
  p26

private def mCapR_35 : MarkedCapK3Spec :=
  { atomIdx := 23, tau := false, eqR := [], eqI := [(2, 5)],
    nQ := 17, qMap := #[0, 1, 2, 3, 4, 2, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16], repMap := #[0, 1, 2, 3, 4, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17], prog := mCapR_prog_35 }
private def mCapR_prog_36 : K3Prog :=
  let p0 := SingleRuleK3.K3Prog.seedK3 0 1 2
  let p1 := SingleRuleK3.K3Prog.glueK3 p0 0 2 5
  let p2 := SingleRuleK3.K3Prog.glueK3 p1 0 5 4
  let p3 := SingleRuleK3.K3Prog.glueK3 p2 0 4 9
  let p4 := SingleRuleK3.K3Prog.glueK3 p3 1 2 3
  let p5 := SingleRuleK3.K3Prog.glueK3 p4 1 3 17
  let p6 := SingleRuleK3.K3Prog.glueK3 p5 2 3 7
  let p7 := SingleRuleK3.K3Prog.glueK3 p6 2 5 6
  let p8 := SingleRuleK3.K3Prog.glueK3 p7 2 6 12
  let p9 := SingleRuleK3.K3Prog.glueK3 p8 2 7 13
  let p10 := SingleRuleK3.K3Prog.glueK3 p9 2 12 13
  let p11 := SingleRuleK3.K3Prog.glueK3 p10 3 7 15
  let p12 := SingleRuleK3.K3Prog.glueK3 p11 3 15 16
  let p13 := SingleRuleK3.K3Prog.glueK3 p12 3 16 17
  let p14 := SingleRuleK3.K3Prog.glueK3 p13 4 5 8
  let p15 := SingleRuleK3.K3Prog.glueK3 p14 4 8 10
  let p16 := SingleRuleK3.K3Prog.glueK3 p15 4 9 10
  let p17 := SingleRuleK3.K3Prog.glueK3 p16 5 6 8
  let p18 := SingleRuleK3.K3Prog.glueK3 p17 6 8 11
  let p19 := SingleRuleK3.K3Prog.glueK3 p18 6 11 12
  let p20 := SingleRuleK3.K3Prog.glueK3 p19 7 13 14
  let p21 := SingleRuleK3.K3Prog.glueK3 p20 7 14 15
  let p22 := SingleRuleK3.K3Prog.glueK3 p21 8 10 11
  let p23 := SingleRuleK3.K3Prog.forgetVertex p22 2
  let p24 := SingleRuleK3.K3Prog.forgetVertex p23 3
  let p25 := SingleRuleK3.K3Prog.forgetVertex p24 4
  let p26 := SingleRuleK3.K3Prog.forgetVertex p25 5
  let p27 := SingleRuleK3.K3Prog.forgetVertex p26 6
  let p28 := SingleRuleK3.K3Prog.forgetVertex p27 7
  let p29 := SingleRuleK3.K3Prog.forgetVertex p28 8
  p29

private def mCapR_36 : MarkedCapK3Spec :=
  { atomIdx := 27, tau := false, eqR := [], eqI := [(2, 7)],
    nQ := 18, qMap := #[0, 1, 2, 3, 4, 5, 6, 2, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17], repMap := #[0, 1, 2, 3, 4, 5, 6, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18], prog := mCapR_prog_36 }
private def mCapR_prog_37 : K3Prog :=
  let p0 := SingleRuleK3.K3Prog.seedK3 0 1 2
  let p1 := SingleRuleK3.K3Prog.glueK3 p0 0 2 8
  let p2 := SingleRuleK3.K3Prog.glueK3 p1 1 2 16
  let p3 := SingleRuleK3.K3Prog.glueK3 p2 2 8 3
  let p4 := SingleRuleK3.K3Prog.glueK3 p3 2 3 4
  let p5 := SingleRuleK3.K3Prog.glueK3 p4 2 4 5
  let p6 := SingleRuleK3.K3Prog.glueK3 p5 2 5 14
  let p7 := SingleRuleK3.K3Prog.glueK3 p6 2 14 15
  let p8 := SingleRuleK3.K3Prog.glueK3 p7 2 15 16
  let p9 := SingleRuleK3.K3Prog.glueK3 p8 3 4 6
  let p10 := SingleRuleK3.K3Prog.glueK3 p9 3 6 10
  let p11 := SingleRuleK3.K3Prog.glueK3 p10 3 8 9
  let p12 := SingleRuleK3.K3Prog.glueK3 p11 3 9 10
  let p13 := SingleRuleK3.K3Prog.glueK3 p12 4 5 7
  let p14 := SingleRuleK3.K3Prog.glueK3 p13 4 6 7
  let p15 := SingleRuleK3.K3Prog.glueK3 p14 5 7 12
  let p16 := SingleRuleK3.K3Prog.glueK3 p15 5 12 13
  let p17 := SingleRuleK3.K3Prog.glueK3 p16 5 13 14
  let p18 := SingleRuleK3.K3Prog.glueK3 p17 6 7 11
  let p19 := SingleRuleK3.K3Prog.glueK3 p18 6 10 11
  let p20 := SingleRuleK3.K3Prog.glueK3 p19 7 11 12
  let p21 := SingleRuleK3.K3Prog.forgetVertex p20 2
  let p22 := SingleRuleK3.K3Prog.forgetVertex p21 3
  let p23 := SingleRuleK3.K3Prog.forgetVertex p22 4
  let p24 := SingleRuleK3.K3Prog.forgetVertex p23 5
  let p25 := SingleRuleK3.K3Prog.forgetVertex p24 6
  let p26 := SingleRuleK3.K3Prog.forgetVertex p25 7
  p26

private def mCapR_37 : MarkedCapK3Spec :=
  { atomIdx := 29, tau := false, eqR := [], eqI := [(2, 3)],
    nQ := 17, qMap := #[0, 1, 2, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16], repMap := #[0, 1, 2, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17], prog := mCapR_prog_37 }
private def mCapR_prog_38 : K3Prog :=
  let p0 := SingleRuleK3.K3Prog.seedK3 0 1 2
  let p1 := SingleRuleK3.K3Prog.glueK3 p0 0 2 8
  let p2 := SingleRuleK3.K3Prog.glueK3 p1 1 2 16
  let p3 := SingleRuleK3.K3Prog.glueK3 p2 2 8 3
  let p4 := SingleRuleK3.K3Prog.glueK3 p3 2 3 4
  let p5 := SingleRuleK3.K3Prog.glueK3 p4 2 4 5
  let p6 := SingleRuleK3.K3Prog.glueK3 p5 2 5 14
  let p7 := SingleRuleK3.K3Prog.glueK3 p6 2 14 15
  let p8 := SingleRuleK3.K3Prog.glueK3 p7 2 15 16
  let p9 := SingleRuleK3.K3Prog.glueK3 p8 3 4 6
  let p10 := SingleRuleK3.K3Prog.glueK3 p9 3 6 9
  let p11 := SingleRuleK3.K3Prog.glueK3 p10 3 8 9
  let p12 := SingleRuleK3.K3Prog.glueK3 p11 4 5 7
  let p13 := SingleRuleK3.K3Prog.glueK3 p12 4 6 7
  let p14 := SingleRuleK3.K3Prog.glueK3 p13 5 7 12
  let p15 := SingleRuleK3.K3Prog.glueK3 p14 5 12 13
  let p16 := SingleRuleK3.K3Prog.glueK3 p15 5 13 14
  let p17 := SingleRuleK3.K3Prog.glueK3 p16 6 7 10
  let p18 := SingleRuleK3.K3Prog.glueK3 p17 6 9 10
  let p19 := SingleRuleK3.K3Prog.glueK3 p18 7 10 11
  let p20 := SingleRuleK3.K3Prog.glueK3 p19 7 11 12
  let p21 := SingleRuleK3.K3Prog.forgetVertex p20 2
  let p22 := SingleRuleK3.K3Prog.forgetVertex p21 3
  let p23 := SingleRuleK3.K3Prog.forgetVertex p22 4
  let p24 := SingleRuleK3.K3Prog.forgetVertex p23 5
  let p25 := SingleRuleK3.K3Prog.forgetVertex p24 6
  let p26 := SingleRuleK3.K3Prog.forgetVertex p25 7
  p26

private def mCapR_38 : MarkedCapK3Spec :=
  { atomIdx := 30, tau := false, eqR := [], eqI := [(2, 3)],
    nQ := 17, qMap := #[0, 1, 2, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16], repMap := #[0, 1, 2, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17], prog := mCapR_prog_38 }
def mdict200 : MarkedK3Dict :=
  { capsL := #[mCapL_0, mCapL_1, mCapL_2, mCapL_3, mCapL_4, mCapL_5, mCapL_6, mCapL_7, mCapL_8, mCapL_9, mCapL_10, mCapL_11, mCapL_12, mCapL_13, mCapL_14, mCapL_15, mCapL_16],
    bimods := #[mBimod_0, mBimod_1, mBimod_2, mBimod_3, mBimod_4, mBimod_5, mBimod_6, mBimod_7, mBimod_8, mBimod_9, mBimod_10, mBimod_11, mBimod_12, mBimod_13, mBimod_14, mBimod_15, mBimod_16, mBimod_17, mBimod_18, mBimod_19, mBimod_20, mBimod_21, mBimod_22, mBimod_23, mBimod_24, mBimod_25, mBimod_26, mBimod_27, mBimod_28, mBimod_29, mBimod_30, mBimod_31, mBimod_32, mBimod_33, mBimod_34, mBimod_35, mBimod_36, mBimod_37, mBimod_38, mBimod_39, mBimod_40, mBimod_41, mBimod_42, mBimod_43, mBimod_44, mBimod_45, mBimod_46, mBimod_47, mBimod_48, mBimod_49, mBimod_50, mBimod_51, mBimod_52, mBimod_53, mBimod_54, mBimod_55, mBimod_56, mBimod_57, mBimod_58, mBimod_59, mBimod_60, mBimod_61, mBimod_62, mBimod_63, mBimod_64, mBimod_65, mBimod_66, mBimod_67, mBimod_68, mBimod_69, mBimod_70, mBimod_71, mBimod_72, mBimod_73, mBimod_74, mBimod_75, mBimod_76, mBimod_77, mBimod_78, mBimod_79, mBimod_80, mBimod_81, mBimod_82, mBimod_83, mBimod_84, mBimod_85, mBimod_86, mBimod_87, mBimod_88, mBimod_89, mBimod_90, mBimod_91, mBimod_92, mBimod_93, mBimod_94, mBimod_95, mBimod_96, mBimod_97, mBimod_98, mBimod_99, mBimod_100, mBimod_101, mBimod_102, mBimod_103, mBimod_104, mBimod_105, mBimod_106, mBimod_107, mBimod_108, mBimod_109, mBimod_110, mBimod_111, mBimod_112, mBimod_113, mBimod_114, mBimod_115, mBimod_116, mBimod_117, mBimod_118, mBimod_119, mBimod_120, mBimod_121, mBimod_122, mBimod_123, mBimod_124, mBimod_125, mBimod_126, mBimod_127, mBimod_128, mBimod_129, mBimod_130, mBimod_131, mBimod_132, mBimod_133, mBimod_134, mBimod_135, mBimod_136, mBimod_137, mBimod_138, mBimod_139, mBimod_140, mBimod_141, mBimod_142, mBimod_143],
    capsR := #[mCapR_0, mCapR_1, mCapR_2, mCapR_3, mCapR_4, mCapR_5, mCapR_6, mCapR_7, mCapR_8, mCapR_9, mCapR_10, mCapR_11, mCapR_12, mCapR_13, mCapR_14, mCapR_15, mCapR_16, mCapR_17, mCapR_18, mCapR_19, mCapR_20, mCapR_21, mCapR_22, mCapR_23, mCapR_24, mCapR_25, mCapR_26, mCapR_27, mCapR_28, mCapR_29, mCapR_30, mCapR_31, mCapR_32, mCapR_33, mCapR_34, mCapR_35, mCapR_36, mCapR_37, mCapR_38] }

/-! ## 5. Exact Quotient Graph Coverage & Deductive `evalMarkedWordK3` Soundness / Completeness -/

def capEqAdj (m : Nat) (eqR eqI : List (Nat × Nat)) (u v : Nat) : Bool :=
  (Nat.blt u m && Nat.ble m v && eqR.contains (v - m, u)) ||
  (Nat.ble m u && Nat.blt v m && eqR.contains (u - m, v)) ||
  (Nat.blt u m && Nat.blt v m && (eqI.contains (u, v) || eqI.contains (v, u)))

def bimodEqAdj (m nT : Nat) (eqT eqB eqI : List (Nat × Nat)) (u v : Nat) : Bool :=
  (Nat.blt u m && Nat.ble m v && Nat.blt v (m + nT) && eqT.contains (v - m, u)) ||
  (Nat.ble m u && Nat.blt u (m + nT) && Nat.blt v m && eqT.contains (u - m, v)) ||
  (Nat.blt u m && Nat.ble (m + nT) v && eqB.contains (v - (m + nT), u)) ||
  (Nat.ble (m + nT) u && Nat.blt v m && eqB.contains (u - (m + nT), v)) ||
  (Nat.blt u m && Nat.blt v m && (eqI.contains (u, v) || eqI.contains (v, u)))

def eqReachFuel (adj : Nat → Nat → Bool) (tot : Nat) : Nat → Nat → Nat → Bool
  | 0, u, tgt => u == tgt
  | fuel + 1, u, tgt =>
      (u == tgt) || (List.range tot).any (fun w => adj u w && eqReachFuel adj tot fuel w tgt)

theorem eqReachFuel_preserves (adj : Nat → Nat → Bool) (tot : Nat) (preCol : Nat → Color4)
    (hAdj : ∀ u v, u < tot → v < tot → adj u v = true → preCol u = preCol v) :
    ∀ fuel u tgt, u < tot → tgt < tot → eqReachFuel adj tot fuel u tgt = true → preCol u = preCol tgt
  | 0, u, tgt, _, _, hr => by
      simp only [eqReachFuel, beq_iff_eq] at hr; subst hr; rfl
  | fuel + 1, u, tgt, hu, htgt, hr => by
      simp only [eqReachFuel, Bool.or_eq_true, beq_iff_eq, List.any_eq_true,
        List.mem_range, Bool.and_eq_true] at hr
      rcases hr with rfl | ⟨w, hw, hadj_uw, hrest⟩
      · rfl
      · exact (hAdj u w hu hw hadj_uw).trans
          (eqReachFuel_preserves adj tot preCol hAdj fuel w tgt hw htgt hrest)

def checkMarkedCapSpec (caps : Array CapAtomSpec) (S : MarkedCapK3Spec) : Bool :=
  Nat.blt S.atomIdx caps.size &&
  startsFromSeedK3 S.prog &&
  Nat.blt S.nQ 1000 &&
  (let Co := (caps[S.atomIdx]!).orient S.tau
   let m := Co.mLocal
   let nR := Co.nRing
   let tot := m + nR
   let ringAdjL := Co.ringAdj.toList.map Array.toList
   let intAdjL := Co.intAdj.toList.map Array.toList
   let portQs := [S.qMap[Co.poleU]!, S.qMap[Co.poleV]!] ++ (List.range nR).map (fun s => S.qMap[m + s]!)
   decide (m ≤ Co.ringAdj.size) && decide (m ≤ Co.intAdj.size) &&
   decide (Co.poleU < m) && decide (Co.poleV < m) &&
   ((List.range m).all fun a =>
     (ringAdjL.getD a []).all (fun t => Nat.blt t nR) &&
     (intAdjL.getD a []).all (fun b => Nat.blt b m)) &&
   (S.qMap.size == tot) && (S.repMap.size == S.nQ) &&
   ((List.range tot).all fun v => Nat.blt S.qMap[v]! S.nQ) &&
   ((List.range S.nQ).all fun q => Nat.blt S.repMap[q]! tot && (S.qMap[S.repMap[q]!]! == q)) &&
   (S.eqR.all fun (t, x) =>
     Nat.blt t nR && Nat.blt x m && (ringAdjL.getD x []).contains t && (S.qMap[m + t]! == S.qMap[x]!)) &&
   (S.eqI.all fun (y, x) =>
     Nat.blt y m && Nat.blt x m &&
     ((Nat.blt y x && (intAdjL.getD x []).contains y) || (Nat.blt x y && (intAdjL.getD y []).contains x)) &&
     (S.qMap[y]! == S.qMap[x]!)) &&
   ((List.range tot).all fun v =>
     eqReachFuel (capEqAdj m S.eqR S.eqI) tot tot v S.repMap[S.qMap[v]!]!) &&
   match traceMarkedProg S.prog with
   | none => false
   | some (forg, edges) =>
       (edges.all fun (u, v) => Nat.blt u S.nQ && Nat.blt v S.nQ) &&
       (portQs.all fun q => !(forg.contains q)) &&
       ((List.range S.nQ).all fun q => portQs.contains q || forg.contains q) &&
       ((List.range m).all fun x =>
         ((ringAdjL.getD x []).all fun t => S.eqR.contains (t, x) || hasUndirEdge edges S.qMap[x]! S.qMap[m + t]!) &&
         ((intAdjL.getD x []).all fun y => Nat.ble x y || S.eqI.contains (y, x) || S.eqI.contains (x, y) || hasUndirEdge edges S.qMap[y]! S.qMap[x]!)) &&
       (edges.all fun (u, v) =>
         ((List.range m).any fun x =>
           ((ringAdjL.getD x []).any fun t => !S.eqR.contains (t, x) &&
             ((u == S.qMap[x]! && v == S.qMap[m + t]!) || (v == S.qMap[x]! && u == S.qMap[m + t]!))) ||
           ((intAdjL.getD x []).any fun y => Nat.blt y x && !S.eqI.contains (y, x) && !S.eqI.contains (x, y) &&
             ((u == S.qMap[y]! && v == S.qMap[x]!) || (v == S.qMap[y]! && u == S.qMap[x]!)))) ||
         ((List.range (nR - 1)).any fun s =>
           (u == S.qMap[m + s]! && v == S.qMap[m + s + 1]!) ||
           (v == S.qMap[m + s]! && u == S.qMap[m + s + 1]!))))

def checkMarkedBimodSpec (bimods : Array BimodAtomSpec) (S : MarkedBimodK3Spec) : Bool :=
  Nat.blt S.atomIdx bimods.size &&
  startsFromSeedK3 S.prog &&
  Nat.blt S.nQ 1000 &&
  (let Mo := (bimods[S.atomIdx]!).orient S.tau
   let m := Mo.mLocal
   let nT := Mo.nTop
   let nB := Mo.nBot
   let tot := m + nT + nB
   let topAdjL := Mo.topAdj.toList.map Array.toList
   let botAdjL := Mo.botAdj.toList.map Array.toList
   let intAdjL := Mo.intAdj.toList.map Array.toList
   let portQs := [S.qMap[Mo.lu1]!, S.qMap[Mo.lv1]!, S.qMap[Mo.lu2]!, S.qMap[Mo.lv2]!] ++
     (List.range (nT + nB)).map (fun s => S.qMap[m + s]!)
   decide (m ≤ Mo.topAdj.size) && decide (m ≤ Mo.botAdj.size) && decide (m ≤ Mo.intAdj.size) &&
   decide (Mo.lu1 < m) && decide (Mo.lv1 < m) && decide (Mo.lu2 < m) && decide (Mo.lv2 < m) &&
   ((List.range m).all fun a =>
     (topAdjL.getD a []).all (fun t => Nat.blt t nT) &&
     (botAdjL.getD a []).all (fun t => Nat.blt t nB) &&
     (intAdjL.getD a []).all (fun b => Nat.blt b m)) &&
   (S.qMap.size == tot) && (S.repMap.size == S.nQ) &&
   ((List.range tot).all fun v => Nat.blt S.qMap[v]! S.nQ) &&
   ((List.range S.nQ).all fun q => Nat.blt S.repMap[q]! tot && (S.qMap[S.repMap[q]!]! == q)) &&
   (S.eqT.all fun (t, x) =>
     Nat.blt t nT && Nat.blt x m && (topAdjL.getD x []).contains t && (S.qMap[m + t]! == S.qMap[x]!)) &&
   (S.eqB.all fun (t, x) =>
     Nat.blt t nB && Nat.blt x m && (botAdjL.getD x []).contains t && (S.qMap[m + nT + t]! == S.qMap[x]!)) &&
   (S.eqI.all fun (y, x) =>
     Nat.blt y m && Nat.blt x m &&
     ((Nat.blt y x && (intAdjL.getD x []).contains y) || (Nat.blt x y && (intAdjL.getD y []).contains x)) &&
     (S.qMap[y]! == S.qMap[x]!)) &&
   ((List.range tot).all fun v =>
     eqReachFuel (bimodEqAdj m nT S.eqT S.eqB S.eqI) tot tot v S.repMap[S.qMap[v]!]!) &&
   match traceMarkedProg S.prog with
   | none => false
   | some (forg, edges) =>
       (edges.all fun (u, v) => Nat.blt u S.nQ && Nat.blt v S.nQ) &&
       (portQs.all fun q => !(forg.contains q)) &&
       ((List.range S.nQ).all fun q => portQs.contains q || forg.contains q) &&
       ((List.range m).all fun x =>
         ((topAdjL.getD x []).all fun t => S.eqT.contains (t, x) || hasUndirEdge edges S.qMap[x]! S.qMap[m + t]!) &&
         ((botAdjL.getD x []).all fun t => S.eqB.contains (t, x) || hasUndirEdge edges S.qMap[x]! S.qMap[m + nT + t]!) &&
         ((intAdjL.getD x []).all fun y => Nat.ble x y || S.eqI.contains (y, x) || S.eqI.contains (x, y) || hasUndirEdge edges S.qMap[y]! S.qMap[x]!)) &&
       (edges.all fun (u, v) =>
         ((List.range m).any fun x =>
           ((topAdjL.getD x []).any fun t => !S.eqT.contains (t, x) &&
             ((u == S.qMap[x]! && v == S.qMap[m + t]!) || (v == S.qMap[x]! && u == S.qMap[m + t]!))) ||
           ((botAdjL.getD x []).any fun t => !S.eqB.contains (t, x) &&
             ((u == S.qMap[x]! && v == S.qMap[m + nT + t]!) || (v == S.qMap[x]! && u == S.qMap[m + nT + t]!))) ||
           ((intAdjL.getD x []).any fun y => Nat.blt y x && !S.eqI.contains (y, x) && !S.eqI.contains (x, y) &&
             ((u == S.qMap[y]! && v == S.qMap[x]!) || (v == S.qMap[y]! && u == S.qMap[x]!)))) ||
         ((List.range (nT - 1)).any fun s =>
           (u == S.qMap[m + s]! && v == S.qMap[m + s + 1]!) ||
           (v == S.qMap[m + s]! && u == S.qMap[m + s + 1]!)) ||
         ((List.range (nB - 1)).any fun s =>
           (u == S.qMap[m + nT + s]! && v == S.qMap[m + nT + s + 1]!) ||
           (v == S.qMap[m + nT + s]! && u == S.qMap[m + nT + s + 1]!))))

def checkMarkedK3Dict (dict : PrimeDict) (md : MarkedK3Dict) : Bool :=
  md.capsL.toList.all (checkMarkedCapSpec dict.capsL) &&
  md.bimods.toList.all (checkMarkedBimodSpec dict.bimods) &&
  md.capsR.toList.all (checkMarkedCapSpec dict.capsR)

set_option maxRecDepth 2000000 in
set_option maxHeartbeats 8000000 in
/-- **Pure-Kernel 200-Quotient `seedK3` Coverage Certificate (`0` `native_decide`)**:
Every one of the `200` marked C-quotient `K3Prog` programs (`17 L + 144 M + 39 R`) starts at
`seedK3` and matches its exact quotient equality & inequality graph. -/
theorem mdict200_valid_from_seedK3 :
    checkMarkedK3Dict dict79Exec mdict200 = true := by
  decide +kernel

/-! ## 6. Deductive `evalMarkedWordK3` Soundness & `XCompat` Completeness (`0` DFS Fallback) -/

def markedCapPortPairs (S : MarkedCapK3Spec) (m nR poleU poleV arcCode : Nat)
    (cu cv : Color4) : List (Nat × Color4) :=
  [(S.qMap[poleU]!, cu), (S.qMap[poleV]!, cv)] ++
  (List.range nR).map (fun s => (S.qMap[m + s]!, FastTangleExec.colFin arcCode s))

def evalMarkedCapK3 (S : MarkedCapK3Spec) (m nR poleU poleV arcCode : Nat)
    (cu cv : Color4) : Bool :=
  let ports := markedCapPortPairs S m nR poleU poleV arcCode cu cv
  portsConsistent ports && SingleRuleK3.acceptsColoring S.prog (portLookup ports)

def markedBimodPortPairs (S : MarkedBimodK3Spec) (m nT nB lu1 lv1 lu2 lv2 topCode botCode : Nat)
    (cu1 cv1 cu2 cv2 : Color4) : List (Nat × Color4) :=
  [(S.qMap[lu1]!, cu1), (S.qMap[lv1]!, cv1), (S.qMap[lu2]!, cu2), (S.qMap[lv2]!, cv2)] ++
  (List.range nT).map (fun s => (S.qMap[m + s]!, FastTangleExec.colFin topCode s)) ++
  (List.range nB).map (fun s => (S.qMap[m + nT + s]!, FastTangleExec.colFin botCode s))

def evalMarkedBimodK3 (S : MarkedBimodK3Spec) (m nT nB lu1 lv1 lu2 lv2 topCode botCode : Nat)
    (cu1 cv1 cu2 cv2 : Color4) : Bool :=
  let ports := markedBimodPortPairs S m nT nB lu1 lv1 lu2 lv2 topCode botCode cu1 cv1 cu2 cv2
  portsConsistent ports && SingleRuleK3.acceptsColoring S.prog (portLookup ports)

def findMarkedCapSpec? (arr : Array MarkedCapK3Spec) (atomIdx : Nat) (tau : Bool)
    (eqR eqI : List (Nat × Nat)) : Option MarkedCapK3Spec :=
  arr.toList.find? fun S =>
    (S.atomIdx == atomIdx) && (S.tau == tau) && (S.eqR == eqR) && (S.eqI == eqI)

def findMarkedBimodSpec? (arr : Array MarkedBimodK3Spec) (atomIdx : Nat) (tau : Bool)
    (eqT eqB eqI : List (Nat × Nat)) : Option MarkedBimodK3Spec :=
  arr.toList.find? fun S =>
    (S.atomIdx == atomIdx) && (S.tau == tau) &&
    (S.eqT == eqT) && (S.eqB == eqB) && (S.eqI == eqI)

def checkCapSlotInK3Dict (arr : Array MarkedCapK3Spec) (atomIdx : Nat) (tau : Bool)
    (eqR eqI : List (Nat × Nat)) : Bool :=
  (eqR.isEmpty && eqI.isEmpty) || (findMarkedCapSpec? arr atomIdx tau eqR eqI).isSome

def checkBimodSlotInK3Dict (arr : Array MarkedBimodK3Spec) (atomIdx : Nat) (tau : Bool)
    (eqT eqB eqI : List (Nat × Nat)) : Bool :=
  (eqT.isEmpty && eqB.isEmpty && eqI.isEmpty) ||
  (findMarkedBimodSpec? arr atomIdx tau eqT eqB eqI).isSome

def checkWordMarkedInK3Dict (md : MarkedK3Dict) (W : FastTangleExec.GluingWordSpec)
    (ms : FastTangleExec.MarkedSlotArgs) : Bool :=
  checkCapSlotInK3Dict md.capsL W.lIdx W.lTau ms.lEqR ms.lEqI &&
  checkCapSlotInK3Dict md.capsR W.rIdx W.rTau ms.rEqR ms.rEqI &&
  (List.range W.mids.size).all fun i =>
    let (mIdx, mTau) := W.mids[i]!
    checkBimodSlotInK3Dict md.bimods mIdx mTau (ms.mEqT[i]!) (ms.mEqB[i]!) (ms.mEqI[i]!)

def evalMarkedCapSlotK3 (caps : Array FastTangleExec.CapAtomSpec)
    (mCaps : Array MarkedCapK3Spec) (atomIdx : Nat) (tau : Bool)
    (eqR eqI : List (Nat × Nat)) (arcCode : Nat) (cu cv : TangleEngine.Col4) : Bool :=
  let C := caps[atomIdx]!
  if eqR.isEmpty && eqI.isEmpty then
    TangleEngine.lookupCapOp C.toTE tau arcCode cu cv
  else
    match findMarkedCapSpec? mCaps atomIdx tau eqR eqI with
    | some S =>
        let Co := C.orient tau
        evalMarkedCapK3 S Co.mLocal Co.nRing Co.poleU Co.poleV arcCode cu cv
    | none => false

def evalMarkedBimodSlotK3 (bimods : Array FastTangleExec.BimodAtomSpec)
    (mBimods : Array MarkedBimodK3Spec) (atomIdx : Nat) (tau : Bool)
    (eqT eqB eqI : List (Nat × Nat)) (topCode botCode : Nat)
    (cu1 cv1 cu2 cv2 : TangleEngine.Col4) : Bool :=
  let M := bimods[atomIdx]!
  if eqT.isEmpty && eqB.isEmpty && eqI.isEmpty then
    TangleEngine.lookupBimodOp M.toTE tau topCode botCode cu1 cv1 cu2 cv2
  else
    match findMarkedBimodSpec? mBimods atomIdx tau eqT eqB eqI with
    | some S =>
        let Mo := M.orient tau
        evalMarkedBimodK3 S Mo.mLocal Mo.nTop Mo.nBot Mo.lu1 Mo.lv1 Mo.lu2 Mo.lv2
          topCode botCode cu1 cv1 cu2 cv2
    | none => false

def evalMarkedWordK3 (dict : FastTangleExec.PrimeDict) (md : MarkedK3Dict)
    (W : FastTangleExec.GluingWordSpec) (ms : FastTangleExec.MarkedSlotArgs) (k : Nat) : Bool :=
  let CL := (dict.capsL[W.lIdx]!.toTE).orient W.lTau
  let lCode := TangleEngine.sliceCode CL.nRing (fun s => W.emb.lRingMap[s]!) k
  let initMask := evalMarkedCapSlotK3 dict.capsL md.capsL W.lIdx W.lTau ms.lEqR ms.lEqI lCode
  let finalMask := (List.range W.mids.size).foldl (fun mask i =>
    let (mIdx, mTau) := W.mids[i]!
    let Mo := (dict.bimods[mIdx]!.toTE).orient mTau
    let topCode := TangleEngine.sliceCode Mo.nTop (fun s => (W.emb.mTopMaps[i]!)[s]!) k
    let botCode := TangleEngine.sliceCode Mo.nBot (fun s => (W.emb.mBotMaps[i]!)[s]!) k
    TangleEngine.applyTrans
      (evalMarkedBimodSlotK3 dict.bimods md.bimods mIdx mTau
        (ms.mEqT[i]!) (ms.mEqB[i]!) (ms.mEqI[i]!) topCode botCode) mask) initMask
  let CR := (dict.capsR[W.rIdx]!.toTE).orient W.rTau
  let rCode := TangleEngine.sliceCode CR.nRing (fun s => W.emb.rRingMap[s]!) k
  let rMask := evalMarkedCapSlotK3 dict.capsR md.capsR W.rIdx W.rTau ms.rEqR ms.rEqI rCode
  TangleEngine.pairContract finalMask rMask

theorem markedCapSpec_sound {caps : Array CapAtomSpec} {S : MarkedCapK3Spec}
    (hSpec : checkMarkedCapSpec caps S = true)
    (arcCode : Nat) (cu cv : TangleEngine.Col4)
    (hHit : evalMarkedCapK3 S ((caps[S.atomIdx]!).orient S.tau).mLocal
              ((caps[S.atomIdx]!).orient S.tau).nRing
              ((caps[S.atomIdx]!).orient S.tau).poleU
              ((caps[S.atomIdx]!).orient S.tau).poleV arcCode cu cv = true) :
    ∃ cols : Nat → TangleEngine.Col4,
      cols ((caps[S.atomIdx]!.toTE).orient S.tau).poleU = cu ∧
      cols ((caps[S.atomIdx]!.toTE).orient S.tau).poleV = cv ∧
      TangleEngine.CapValidCol ((caps[S.atomIdx]!.toTE).orient S.tau) S.eqR S.eqI arcCode cols := by
  unfold checkMarkedCapSpec at hSpec
  cases htr : traceMarkedProg S.prog with
  | none => simp [htr] at hSpec
  | some fe =>
    rcases fe with ⟨forg, edges⟩
    rw [htr] at hSpec
    dsimp only at hSpec
    repeat rw [Bool.and_eq_true] at hSpec
    repeat rw [and_assoc] at hSpec
    rcases hSpec with ⟨_, _, _, hrsz, hisz, hpu, hpv, hadj_wf, hqsz, _, _, _,
      heqR_ok, heqI_ok, _, _, hport_nf, _, hfwd, _⟩
    replace hrsz := of_decide_eq_true hrsz
    replace hisz := of_decide_eq_true hisz
    replace hpu := of_decide_eq_true hpu
    replace hpv := of_decide_eq_true hpv
    replace hqsz := beq_iff_eq.1 hqsz
    set Co := (caps[S.atomIdx]!).orient S.tau
    set m := Co.mLocal
    set nR := Co.nRing
    let ringAdjL := Co.ringAdj.toList.map Array.toList
    let intAdjL := Co.intAdj.toList.map Array.toList
    let portQs := [S.qMap[Co.poleU]!, S.qMap[Co.poleV]!] ++ (List.range nR).map (fun s => S.qMap[m + s]!)
    obtain ⟨_, _, htr_iff⟩ := traceMarkedProg_iff S.prog htr
    unfold evalMarkedCapK3 at hHit
    simp only [Bool.and_eq_true, SingleRuleK3.evalK3Prog_iff_validColoring, htr_iff] at hHit
    rcases hHit with ⟨hCons, hEx⟩
    set ports := markedCapPortPairs S m nR Co.poleU Co.poleV arcCode cu cv
    obtain ⟨colFull, hagree, hEdges⟩ := existForg_elim forg (portLookup ports) hEx
    have hnforg : ∀ q ∈ portQs, forg.contains q = false := by
      intro q hq
      have h := List.all_eq_true.1 hport_nf q hq
      simpa using h
    have hpu_col : colFull (S.qMap[Co.poleU]!) = cu := by
      rw [hagree _ (hnforg _ (List.mem_append_left _ List.mem_cons_self))]
      exact portLookup_of_consistent hCons (List.mem_append_left _ List.mem_cons_self)
    have hpv_col : colFull (S.qMap[Co.poleV]!) = cv := by
      rw [hagree _ (hnforg _ (List.mem_append_left _ (List.mem_cons_of_mem _ List.mem_cons_self)))]
      exact portLookup_of_consistent hCons (List.mem_append_left _ (List.mem_cons_of_mem _ List.mem_cons_self))
    have hr_col : ∀ t < nR, colFull (S.qMap[m + t]!) = TangleEngine.colFin arcCode t := by
      intro t ht
      have hq_mem : S.qMap[m + t]! ∈ portQs :=
        List.mem_append_right _ (List.mem_map.2 ⟨t, List.mem_range.2 ht, rfl⟩)
      rw [hagree _ (hnforg _ hq_mem)]
      apply portLookup_of_consistent hCons
      exact List.mem_append_right _ (List.mem_map.2 ⟨t, List.mem_range.2 ht, rfl⟩)
    rw [FastTangleBridge.CapAtomSpec_orient_toTE]
    refine ⟨fun x => colFull (S.qMap[x]!), hpu_col, hpv_col, ?_, ?_⟩
    · intro x hx t ht
      dsimp only [FastTangleExec.CapAtomSpec.toTE] at hx ht
      change x < m at hx
      change t ∈ Co.ringAdj[x]! at ht
      have hget : ringAdjL.getD x [] = (Co.ringAdj[x]'(by omega)).toList := by
        rw [list_getD_eq_getElem ringAdjL x [] (by simp [ringAdjL]; omega)]; simp [ringAdjL]
      have ht_mem : t ∈ ringAdjL.getD x [] := by
        rw [hget, Array.mem_toList_iff]; rw [getElem!_pos _ x (by omega)] at ht; exact ht
      have hwf_x := List.all_eq_true.1 hadj_wf x (List.mem_range.2 hx)
      simp only [Bool.and_eq_true] at hwf_x
      have ht_lt : t < nR := blt_iff.1 (List.all_eq_true.1 hwf_x.1 t ht_mem)
      constructor
      · intro hc
        dsimp only
        have hok := List.all_eq_true.1 heqR_ok (t, x) (List.contains_iff_mem.1 hc)
        simp only [Bool.and_eq_true, beq_iff_eq] at hok
        rw [← hr_col t ht_lt, hok.2]
      · intro hnc
        dsimp only
        have hfx := List.all_eq_true.1 hfwd x (List.mem_range.2 hx)
        simp only [Bool.and_eq_true] at hfx
        have hed := List.all_eq_true.1 hfx.1 t ht_mem
        rw [hnc, Bool.false_or] at hed
        rw [← hr_col t ht_lt]
        exact (hasUndirEdge_sound hEdges hed).symm
    · intro x hx y hy hyx
      dsimp only [FastTangleExec.CapAtomSpec.toTE] at hx hy
      change x < m at hx
      change y ∈ Co.intAdj[x]! at hy
      have hget : intAdjL.getD x [] = (Co.intAdj[x]'(by omega)).toList := by
        rw [list_getD_eq_getElem intAdjL x [] (by simp [intAdjL]; omega)]; simp [intAdjL]
      have hy_mem : y ∈ intAdjL.getD x [] := by
        rw [hget, Array.mem_toList_iff]; rw [getElem!_pos _ x (by omega)] at hy; exact hy
      constructor
      · intro hc
        dsimp only
        rw [Bool.or_eq_true] at hc
        rcases hc with h1 | h2
        · have hok := List.all_eq_true.1 heqI_ok (y, x) (List.contains_iff_mem.1 h1)
          simp only [Bool.and_eq_true, beq_iff_eq] at hok
          rw [hok.2]
        · have hok := List.all_eq_true.1 heqI_ok (x, y) (List.contains_iff_mem.1 h2)
          simp only [Bool.and_eq_true, beq_iff_eq] at hok
          rw [hok.2]
      · intro hnc
        dsimp only
        simp only [Bool.or_eq_false_iff] at hnc
        have hfx := List.all_eq_true.1 hfwd x (List.mem_range.2 hx)
        simp only [Bool.and_eq_true] at hfx
        have hed := List.all_eq_true.1 hfx.2 y hy_mem
        have hbf : Nat.ble x y = false := by cases h : Nat.ble x y with | false => rfl | true => exfalso; have := ble_iff.1 h; omega
        rw [hbf, hnc.1, hnc.2, Bool.false_or, Bool.false_or, Bool.false_or] at hed
        exact hasUndirEdge_sound hEdges hed

theorem markedCapSpec_complete {caps : Array CapAtomSpec} {S : MarkedCapK3Spec}
    (hSpec : checkMarkedCapSpec caps S = true)
    (arcCode : Nat)
    (hProp : TangleEngine.isProperOpenArc ((caps[S.atomIdx]!.toTE).orient S.tau).nRing arcCode = true)
    (cols : Nat → TangleEngine.Col4)
    (hV : TangleEngine.CapValidCol ((caps[S.atomIdx]!.toTE).orient S.tau) S.eqR S.eqI arcCode cols) :
    let Co := (caps[S.atomIdx]!).orient S.tau
    evalMarkedCapK3 S Co.mLocal Co.nRing Co.poleU Co.poleV arcCode
      (cols ((caps[S.atomIdx]!.toTE).orient S.tau).poleU)
      (cols ((caps[S.atomIdx]!.toTE).orient S.tau).poleV) = true := by
  rw [FastTangleBridge.CapAtomSpec_orient_toTE] at hProp hV ⊢
  unfold checkMarkedCapSpec at hSpec
  cases htr : traceMarkedProg S.prog with
  | none => simp [htr] at hSpec
  | some fe =>
    rcases fe with ⟨forg, edges⟩
    rw [htr] at hSpec
    dsimp only [FastTangleExec.CapAtomSpec.toTE] at hSpec hProp ⊢
    repeat rw [Bool.and_eq_true] at hSpec
    repeat rw [and_assoc] at hSpec
    rcases hSpec with ⟨_, _, _, hrsz, hisz, hpu, hpv, hadj_wf, hqsz, hrsz_rep,
      hq_lt, hrep_ok, heqR_ok, heqI_ok, hreach_all, hed_lt, _, hcov_q, _, hconv⟩
    replace hrsz := of_decide_eq_true hrsz
    replace hisz := of_decide_eq_true hisz
    replace hpu := of_decide_eq_true hpu
    replace hpv := of_decide_eq_true hpv
    replace hqsz := beq_iff_eq.1 hqsz
    replace hrsz_rep := beq_iff_eq.1 hrsz_rep
    set Co := (caps[S.atomIdx]!).orient S.tau
    set m := Co.mLocal
    set nR := Co.nRing
    set tot := m + nR
    let ringAdjL := Co.ringAdj.toList.map Array.toList
    let intAdjL := Co.intAdj.toList.map Array.toList
    let portQs := [S.qMap[Co.poleU]!, S.qMap[Co.poleV]!] ++ (List.range nR).map (fun s => S.qMap[m + s]!)
    let preCol : Nat → Color4 := fun v => if v < m then cols v else FastTangleExec.colFin arcCode (v - m)
    have hAdj : ∀ u v, u < tot → v < tot → capEqAdj m S.eqR S.eqI u v = true → preCol u = preCol v := by
      intro u v hu hv hadj
      unfold capEqAdj at hadj
      simp only [Bool.or_eq_true, Bool.and_eq_true, Nat.blt_eq, Nat.ble_eq] at hadj
      rcases hadj with (⟨⟨hum, hmv⟩, hmem⟩ | ⟨⟨hmu, hvm⟩, hmem⟩) | ⟨⟨hum, hvm⟩, hmem⟩
      · have hok := List.all_eq_true.1 heqR_ok (v - m, u) (List.contains_iff_mem.1 hmem)
        simp only [Bool.and_eq_true, Nat.blt_eq] at hok
        have hget : ringAdjL.getD u [] = (Co.ringAdj[u]'(by omega)).toList := by
          rw [list_getD_eq_getElem ringAdjL u [] (by simp [ringAdjL]; omega)]; simp [ringAdjL]
        have ht_in : (v - m) ∈ Co.toTE.ringAdj[u]! := by
          dsimp [FastTangleExec.CapAtomSpec.toTE]
          rw [getElem!_pos _ u (by omega), ← Array.mem_toList_iff, ← hget]
          exact List.contains_iff_mem.1 hok.1.2
        have heq_col := (hV.1 u hum (v - m) ht_in).1 hmem
        have hnlt : ¬ (v < m) := by omega
        dsimp [preCol]; rw [ite_eq_left hum, ite_eq_right hnlt]; exact heq_col.symm
      · have hok := List.all_eq_true.1 heqR_ok (u - m, v) (List.contains_iff_mem.1 hmem)
        simp only [Bool.and_eq_true, Nat.blt_eq] at hok
        have hget : ringAdjL.getD v [] = (Co.ringAdj[v]'(by omega)).toList := by
          rw [list_getD_eq_getElem ringAdjL v [] (by simp [ringAdjL]; omega)]; simp [ringAdjL]
        have ht_in : (u - m) ∈ Co.toTE.ringAdj[v]! := by
          dsimp [FastTangleExec.CapAtomSpec.toTE]
          rw [getElem!_pos _ v (by omega), ← Array.mem_toList_iff, ← hget]
          exact List.contains_iff_mem.1 hok.1.2
        have heq_col := (hV.1 v hvm (u - m) ht_in).1 hmem
        have hnlt : ¬ (u < m) := by omega
        dsimp [preCol]; rw [ite_eq_right hnlt, ite_eq_left hvm]; exact heq_col
      · dsimp [preCol]; rw [ite_eq_left hum, ite_eq_left hvm]
        rcases hmem with h1 | h2
        · have hok := List.all_eq_true.1 heqI_ok (u, v) (List.contains_iff_mem.1 h1)
          simp only [Bool.and_eq_true, Bool.or_eq_true, Nat.blt_eq] at hok
          rcases hok.1.2 with ⟨huv, hin⟩ | ⟨hvu, hin⟩
          · have hget : intAdjL.getD v [] = (Co.intAdj[v]'(by omega)).toList := by
              rw [list_getD_eq_getElem intAdjL v [] (by simp [intAdjL]; omega)]; simp [intAdjL]
            have hu_in : u ∈ Co.toTE.intAdj[v]! := by
              dsimp [FastTangleExec.CapAtomSpec.toTE]
              rw [getElem!_pos _ v (by omega), ← Array.mem_toList_iff, ← hget]
              exact List.contains_iff_mem.1 hin
            exact (hV.2 v hvm u hu_in huv).1 (Bool.or_eq_true_iff.2 (Or.inl h1))
          · have hget : intAdjL.getD u [] = (Co.intAdj[u]'(by omega)).toList := by
              rw [list_getD_eq_getElem intAdjL u [] (by simp [intAdjL]; omega)]; simp [intAdjL]
            have hv_in : v ∈ Co.toTE.intAdj[u]! := by
              dsimp [FastTangleExec.CapAtomSpec.toTE]
              rw [getElem!_pos _ u (by omega), ← Array.mem_toList_iff, ← hget]
              exact List.contains_iff_mem.1 hin
            exact ((hV.2 u hum v hv_in hvu).1 (Bool.or_eq_true_iff.2 (Or.inr h1))).symm
        · have hok := List.all_eq_true.1 heqI_ok (v, u) (List.contains_iff_mem.1 h2)
          simp only [Bool.and_eq_true, Bool.or_eq_true, Nat.blt_eq] at hok
          rcases hok.1.2 with ⟨hvu, hin⟩ | ⟨huv, hin⟩
          · have hget : intAdjL.getD u [] = (Co.intAdj[u]'(by omega)).toList := by
              rw [list_getD_eq_getElem intAdjL u [] (by simp [intAdjL]; omega)]; simp [intAdjL]
            have hv_in : v ∈ Co.toTE.intAdj[u]! := by
              dsimp [FastTangleExec.CapAtomSpec.toTE]
              rw [getElem!_pos _ u (by omega), ← Array.mem_toList_iff, ← hget]
              exact List.contains_iff_mem.1 hin
            exact ((hV.2 u hum v hv_in hvu).1 (Bool.or_eq_true_iff.2 (Or.inl h2))).symm
          · have hget : intAdjL.getD v [] = (Co.intAdj[v]'(by omega)).toList := by
              rw [list_getD_eq_getElem intAdjL v [] (by simp [intAdjL]; omega)]; simp [intAdjL]
            have hu_in : u ∈ Co.toTE.intAdj[v]! := by
              dsimp [FastTangleExec.CapAtomSpec.toTE]
              rw [getElem!_pos _ v (by omega), ← Array.mem_toList_iff, ← hget]
              exact List.contains_iff_mem.1 hin
            exact (hV.2 v hvm u hu_in huv).1 (Bool.or_eq_true_iff.2 (Or.inr h2))
    let qCol : Nat → Color4 := fun q => preCol (S.repMap[q]!)
    have hqCol_eq : ∀ v < tot, qCol (S.qMap[v]!) = preCol v := by
      intro v hv
      have hqv : S.qMap[v]! < S.nQ := blt_iff.1 (List.all_eq_true.1 hq_lt v (List.mem_range.2 hv))
      have hrv := List.all_eq_true.1 hrep_ok (S.qMap[v]!) (List.mem_range.2 hqv)
      simp only [Bool.and_eq_true, Nat.blt_eq] at hrv
      have hrch := List.all_eq_true.1 hreach_all v (List.mem_range.2 hv)
      exact (eqReachFuel_preserves (capEqAdj m S.eqR S.eqI) tot preCol hAdj tot v _ hv hrv.1 hrch).symm
    set ports := markedCapPortPairs S m nR Co.poleU Co.poleV arcCode (cols Co.poleU) (cols Co.poleV)
    have hports_map : ports = portQs.map (fun q => (q, qCol q)) := by
      unfold ports markedCapPortPairs portQs
      rw [List.map_append]
      congr 1
      · simp only [List.map_cons, List.map_nil, hqCol_eq Co.poleU (by omega),
          hqCol_eq Co.poleV (by omega), preCol, ite_eq_left hpu, ite_eq_left hpv]
      · rw [List.map_map]
        apply List.map_congr_left
        intro s hs
        have hs_lt := List.mem_range.1 hs
        simp only [Function.comp_apply, hqCol_eq (m + s) (by omega), preCol]
        have hnlt : ¬ (m + s < m) := by omega
        simp [hnlt]
    have hCons : portsConsistent ports = true := by
      rw [hports_map]; exact portsConsistent_of_fn qCol portQs
    obtain ⟨_, _, htr_iff⟩ := traceMarkedProg_iff S.prog htr
    unfold evalMarkedCapK3
    simp only [Bool.and_eq_true, SingleRuleK3.evalK3Prog_iff_validColoring, htr_iff]
    refine ⟨hCons, existForg_intro S.nQ forg (portLookup ports) qCol ?_ ?_ ?_⟩
    · intro q hq hnf
      have hcov := List.all_eq_true.1 hcov_q q (List.mem_range.2 hq)
      rw [hnf, Bool.or_false] at hcov
      have hmem : (q, qCol q) ∈ ports := by
        rw [hports_map]; exact List.mem_map.2 ⟨q, List.contains_iff_mem.1 hcov, rfl⟩
      exact portLookup_of_consistent hCons hmem
    · intro c1 c2 hc
      simp only [EdgesProper]
      refine forall₂_congr fun ⟨u, v⟩ he => ?_
      have hub := List.all_eq_true.1 hed_lt (u, v) he
      simp only [Bool.and_eq_true, Nat.blt_eq] at hub
      rw [hc u hub.1, hc v hub.2]
    · intro ⟨u, v⟩ he
      dsimp only
      have hce := List.all_eq_true.1 hconv (u, v) he
      dsimp only at hce
      simp only [Bool.or_eq_true, Bool.and_eq_true, Bool.not_eq_true', List.any_eq_true,
        List.mem_range, Nat.blt_eq, beq_iff_eq, and_assoc] at hce
      rcases hce with ⟨x, hx, (⟨t, ht_mem, hneqR, huv⟩ | ⟨y, hy_mem, hyx, hneqI1, hneqI2, huv⟩)⟩ | ⟨s, hs, huv⟩
      · have hwf_x := List.all_eq_true.1 hadj_wf x (List.mem_range.2 hx)
        simp only [Bool.and_eq_true] at hwf_x
        have ht_lt : t < nR := blt_iff.1 (List.all_eq_true.1 hwf_x.1 t ht_mem)
        have hget : ringAdjL.getD x [] = (Co.ringAdj[x]'(by omega)).toList := by
          rw [list_getD_eq_getElem ringAdjL x [] (by simp [ringAdjL]; omega)]; simp [ringAdjL]
        have ht_in : t ∈ Co.toTE.ringAdj[x]! := by
          dsimp [FastTangleExec.CapAtomSpec.toTE]
          rw [getElem!_pos _ x (by omega), ← Array.mem_toList_iff, ← hget]; exact ht_mem
        have hne := (hV.1 x hx t ht_in).2 hneqR
        have hqx : qCol (S.qMap[x]!) = cols x := by
          rw [hqCol_eq x (by omega)]; dsimp [preCol]; exact ite_eq_left hx
        have hqt : qCol (S.qMap[m + t]!) = TangleEngine.colFin arcCode t := by
          rw [hqCol_eq (m + t) (by omega)]; dsimp [preCol]
          have hnlt : ¬ (m + t < m) := by omega
          rw [ite_eq_right hnlt, Nat.add_sub_cancel_left]; rfl
        rcases huv with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
        · rw [hqx, hqt]; exact hne.symm
        · rw [hqt, hqx]; exact hne
      · have hwf_x := List.all_eq_true.1 hadj_wf x (List.mem_range.2 hx)
        simp only [Bool.and_eq_true] at hwf_x
        have hy_lt : y < m := blt_iff.1 (List.all_eq_true.1 hwf_x.2 y hy_mem)
        have hget : intAdjL.getD x [] = (Co.intAdj[x]'(by omega)).toList := by
          rw [list_getD_eq_getElem intAdjL x [] (by simp [intAdjL]; omega)]; simp [intAdjL]
        have hy_in : y ∈ Co.toTE.intAdj[x]! := by
          dsimp [FastTangleExec.CapAtomSpec.toTE]
          rw [getElem!_pos _ x (by omega), ← Array.mem_toList_iff, ← hget]; exact hy_mem
        have hne := (hV.2 x hx y hy_in hyx).2 (Bool.or_eq_false_iff.2 ⟨hneqI1, hneqI2⟩)
        have hqx : qCol (S.qMap[x]!) = cols x := by
          rw [hqCol_eq x (by omega)]; dsimp [preCol]; exact ite_eq_left hx
        have hqy : qCol (S.qMap[y]!) = cols y := by
          rw [hqCol_eq y (by omega)]; dsimp [preCol]; exact ite_eq_left hy_lt
        rcases huv with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
        · rw [hqy, hqx]; exact hne
        · rw [hqx, hqy]; exact hne.symm
      · simp only [TangleEngine.isProperOpenArc, List.all_eq_true, List.mem_range, bne_iff_ne] at hProp
        have hne_val := hProp s hs
        have hqs : qCol (S.qMap[m + s]!) = FastTangleExec.colFin arcCode s := by
          rw [hqCol_eq (m + s) (by omega)]; dsimp [preCol]
          have hnlt : ¬ (m + s < m) := by omega
          rw [ite_eq_right hnlt, Nat.add_sub_cancel_left]
        have hqs1 : qCol (S.qMap[m + s + 1]!) = FastTangleExec.colFin arcCode (s + 1) := by
          have heq_idx : m + s + 1 = m + (s + 1) := by omega
          rw [heq_idx, hqCol_eq (m + (s + 1)) (by omega)]; dsimp [preCol]
          have hnlt : ¬ (m + (s + 1) < m) := by omega
          rw [ite_eq_right hnlt, Nat.add_sub_cancel_left]
        rcases huv with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
        · rw [hqs, hqs1]; exact fun he => hne_val (congrArg Fin.val he)
        · rw [hqs1, hqs]; exact fun he => hne_val (congrArg Fin.val he.symm)

theorem markedBimodSpec_sound {bimods : Array BimodAtomSpec} {S : MarkedBimodK3Spec}
    (hSpec : checkMarkedBimodSpec bimods S = true)
    (topCode botCode : Nat) (cu1 cv1 cu2 cv2 : TangleEngine.Col4)
    (hHit : let Mo := (bimods[S.atomIdx]!).orient S.tau
            evalMarkedBimodK3 S Mo.mLocal Mo.nTop Mo.nBot Mo.lu1 Mo.lv1 Mo.lu2 Mo.lv2
              topCode botCode cu1 cv1 cu2 cv2 = true) :
    ∃ cols : Nat → TangleEngine.Col4,
      cols ((bimods[S.atomIdx]!.toTE).orient S.tau).lu1 = cu1 ∧
      cols ((bimods[S.atomIdx]!.toTE).orient S.tau).lv1 = cv1 ∧
      cols ((bimods[S.atomIdx]!.toTE).orient S.tau).lu2 = cu2 ∧
      cols ((bimods[S.atomIdx]!.toTE).orient S.tau).lv2 = cv2 ∧
      TangleEngine.BimodValidCol ((bimods[S.atomIdx]!.toTE).orient S.tau) S.eqT S.eqB S.eqI topCode botCode cols := by
  unfold checkMarkedBimodSpec at hSpec
  cases htr : traceMarkedProg S.prog with
  | none => simp [htr] at hSpec
  | some fe =>
    rcases fe with ⟨forg, edges⟩
    rw [htr] at hSpec
    dsimp only at hSpec
    repeat rw [Bool.and_eq_true] at hSpec
    repeat rw [and_assoc] at hSpec
    rcases hSpec with ⟨_, _, _, htsz, hbsz, hisz, hu1, hv1, hu2, hv2, hadj_wf, hqsz, _, _, _,
      heqT_ok, heqB_ok, heqI_ok, _, _, hport_nf, _, hfwd, _⟩
    replace htsz := of_decide_eq_true htsz
    replace hbsz := of_decide_eq_true hbsz
    replace hisz := of_decide_eq_true hisz
    replace hu1 := of_decide_eq_true hu1
    replace hv1 := of_decide_eq_true hv1
    replace hu2 := of_decide_eq_true hu2
    replace hv2 := of_decide_eq_true hv2
    replace hqsz := beq_iff_eq.1 hqsz
    set Mo := (bimods[S.atomIdx]!).orient S.tau
    set m := Mo.mLocal
    set nT := Mo.nTop
    set nB := Mo.nBot
    let topAdjL := Mo.topAdj.toList.map Array.toList
    let botAdjL := Mo.botAdj.toList.map Array.toList
    let intAdjL := Mo.intAdj.toList.map Array.toList
    let portQs := [S.qMap[Mo.lu1]!, S.qMap[Mo.lv1]!, S.qMap[Mo.lu2]!, S.qMap[Mo.lv2]!] ++
      (List.range (nT + nB)).map (fun s => S.qMap[m + s]!)
    obtain ⟨_, _, htr_iff⟩ := traceMarkedProg_iff S.prog htr
    dsimp only at hHit
    unfold evalMarkedBimodK3 at hHit
    simp only [Bool.and_eq_true, SingleRuleK3.evalK3Prog_iff_validColoring, htr_iff] at hHit
    rcases hHit with ⟨hCons, hEx⟩
    set ports := markedBimodPortPairs S m nT nB Mo.lu1 Mo.lv1 Mo.lu2 Mo.lv2 topCode botCode cu1 cv1 cu2 cv2
    obtain ⟨colFull, hagree, hEdges⟩ := existForg_elim forg (portLookup ports) hEx
    have hnforg : ∀ q ∈ portQs, forg.contains q = false := by
      intro q hq
      have h := List.all_eq_true.1 hport_nf q hq
      simpa using h
    have h1_col : colFull (S.qMap[Mo.lu1]!) = cu1 := by
      rw [hagree _ (hnforg _ (List.mem_append_left _ List.mem_cons_self))]
      exact portLookup_of_consistent hCons (List.mem_append_left _ (List.mem_append_left _ List.mem_cons_self))
    have h2_col : colFull (S.qMap[Mo.lv1]!) = cv1 := by
      rw [hagree _ (hnforg _ (List.mem_append_left _ (List.mem_cons_of_mem _ List.mem_cons_self)))]
      exact portLookup_of_consistent hCons (List.mem_append_left _ (List.mem_append_left _ (List.mem_cons_of_mem _ List.mem_cons_self)))
    have h3_col : colFull (S.qMap[Mo.lu2]!) = cu2 := by
      rw [hagree _ (hnforg _ (List.mem_append_left _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self))))]
      exact portLookup_of_consistent hCons (List.mem_append_left _ (List.mem_append_left _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self))))
    have h4_col : colFull (S.qMap[Mo.lv2]!) = cv2 := by
      rw [hagree _ (hnforg _ (List.mem_append_left _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self)))))]
      exact portLookup_of_consistent hCons (List.mem_append_left _ (List.mem_append_left _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self)))))
    have ht_col : ∀ t < nT, colFull (S.qMap[m + t]!) = TangleEngine.colFin topCode t := by
      intro t ht
      have hq_mem : S.qMap[m + t]! ∈ portQs :=
        List.mem_append_right _ (List.mem_map.2 ⟨t, List.mem_range.2 (by omega), rfl⟩)
      rw [hagree _ (hnforg _ hq_mem)]
      apply portLookup_of_consistent hCons
      exact List.mem_append_left _ (List.mem_append_right _ (List.mem_map.2 ⟨t, List.mem_range.2 ht, rfl⟩))
    have hb_col : ∀ t < nB, colFull (S.qMap[m + nT + t]!) = TangleEngine.colFin botCode t := by
      intro t ht
      have hq_mem : S.qMap[m + nT + t]! ∈ portQs := by
        apply List.mem_append_right
        rw [List.mem_map]
        exact ⟨nT + t, List.mem_range.2 (by omega), by congr 1; omega⟩
      rw [hagree _ (hnforg _ hq_mem)]
      apply portLookup_of_consistent hCons
      exact List.mem_append_right _ (List.mem_map.2 ⟨t, List.mem_range.2 ht, rfl⟩)
    rw [FastTangleBridge.BimodAtomSpec_orient_toTE]
    refine ⟨fun x => colFull (S.qMap[x]!), h1_col, h2_col, h3_col, h4_col, ?_, ?_, ?_⟩
    · intro x hx t ht
      dsimp only [FastTangleExec.BimodAtomSpec.toTE] at hx ht
      change x < m at hx
      change t ∈ Mo.topAdj[x]! at ht
      have hget : topAdjL.getD x [] = (Mo.topAdj[x]'(by omega)).toList := by
        rw [list_getD_eq_getElem topAdjL x [] (by simp [topAdjL]; omega)]; simp [topAdjL]
      have ht_mem : t ∈ topAdjL.getD x [] := by
        rw [hget, Array.mem_toList_iff]; rw [getElem!_pos _ x (by omega)] at ht; exact ht
      have hwf_x := List.all_eq_true.1 hadj_wf x (List.mem_range.2 hx)
      simp only [Bool.and_eq_true] at hwf_x
      have ht_lt : t < nT := blt_iff.1 (List.all_eq_true.1 hwf_x.1.1 t ht_mem)
      constructor
      · intro hc
        dsimp only
        have hok := List.all_eq_true.1 heqT_ok (t, x) (List.contains_iff_mem.1 hc)
        simp only [Bool.and_eq_true, beq_iff_eq] at hok
        rw [← ht_col t ht_lt, hok.2]
      · intro hnc
        dsimp only
        have hfx := List.all_eq_true.1 hfwd x (List.mem_range.2 hx)
        simp only [Bool.and_eq_true] at hfx
        have hed := List.all_eq_true.1 hfx.1.1 t ht_mem
        rw [hnc, Bool.false_or] at hed
        rw [← ht_col t ht_lt]
        exact (hasUndirEdge_sound hEdges hed).symm
    · intro x hx t ht
      dsimp only [FastTangleExec.BimodAtomSpec.toTE] at hx ht
      change x < m at hx
      change t ∈ Mo.botAdj[x]! at ht
      have hget : botAdjL.getD x [] = (Mo.botAdj[x]'(by omega)).toList := by
        rw [list_getD_eq_getElem botAdjL x [] (by simp [botAdjL]; omega)]; simp [botAdjL]
      have ht_mem : t ∈ botAdjL.getD x [] := by
        rw [hget, Array.mem_toList_iff]; rw [getElem!_pos _ x (by omega)] at ht; exact ht
      have hwf_x := List.all_eq_true.1 hadj_wf x (List.mem_range.2 hx)
      simp only [Bool.and_eq_true] at hwf_x
      have ht_lt : t < nB := blt_iff.1 (List.all_eq_true.1 hwf_x.1.2 t ht_mem)
      constructor
      · intro hc
        dsimp only
        have hok := List.all_eq_true.1 heqB_ok (t, x) (List.contains_iff_mem.1 hc)
        simp only [Bool.and_eq_true, beq_iff_eq] at hok
        rw [← hb_col t ht_lt, hok.2]
      · intro hnc
        dsimp only
        have hfx := List.all_eq_true.1 hfwd x (List.mem_range.2 hx)
        simp only [Bool.and_eq_true] at hfx
        have hed := List.all_eq_true.1 hfx.1.2 t ht_mem
        rw [hnc, Bool.false_or] at hed
        rw [← hb_col t ht_lt]
        exact (hasUndirEdge_sound hEdges hed).symm
    · intro x hx y hy hyx
      dsimp only [FastTangleExec.BimodAtomSpec.toTE] at hx hy
      change x < m at hx
      change y ∈ Mo.intAdj[x]! at hy
      have hget : intAdjL.getD x [] = (Mo.intAdj[x]'(by omega)).toList := by
        rw [list_getD_eq_getElem intAdjL x [] (by simp [intAdjL]; omega)]; simp [intAdjL]
      have hy_mem : y ∈ intAdjL.getD x [] := by
        rw [hget, Array.mem_toList_iff]; rw [getElem!_pos _ x (by omega)] at hy; exact hy
      constructor
      · intro hc
        dsimp only
        rw [Bool.or_eq_true] at hc
        rcases hc with h1 | h2
        · have hok := List.all_eq_true.1 heqI_ok (y, x) (List.contains_iff_mem.1 h1)
          simp only [Bool.and_eq_true, beq_iff_eq] at hok
          rw [hok.2]
        · have hok := List.all_eq_true.1 heqI_ok (x, y) (List.contains_iff_mem.1 h2)
          simp only [Bool.and_eq_true, beq_iff_eq] at hok
          rw [hok.2]
      · intro hnc
        dsimp only
        simp only [Bool.or_eq_false_iff] at hnc
        have hfx := List.all_eq_true.1 hfwd x (List.mem_range.2 hx)
        simp only [Bool.and_eq_true] at hfx
        have hed := List.all_eq_true.1 hfx.2 y hy_mem
        have hbf : Nat.ble x y = false := by cases h : Nat.ble x y with | false => rfl | true => exfalso; have := ble_iff.1 h; omega
        rw [hbf, hnc.1, hnc.2, Bool.false_or, Bool.false_or, Bool.false_or] at hed
        exact hasUndirEdge_sound hEdges hed

theorem markedBimodSpec_complete {bimods : Array BimodAtomSpec} {S : MarkedBimodK3Spec}
    (hSpec : checkMarkedBimodSpec bimods S = true)
    (topCode botCode : Nat)
    (htP : TangleEngine.isProperOpenArc ((bimods[S.atomIdx]!.toTE).orient S.tau).nTop topCode = true)
    (hbP : TangleEngine.isProperOpenArc ((bimods[S.atomIdx]!.toTE).orient S.tau).nBot botCode = true)
    (cols : Nat → TangleEngine.Col4)
    (hV : TangleEngine.BimodValidCol ((bimods[S.atomIdx]!.toTE).orient S.tau) S.eqT S.eqB S.eqI topCode botCode cols) :
    let Mo := (bimods[S.atomIdx]!).orient S.tau
    evalMarkedBimodK3 S Mo.mLocal Mo.nTop Mo.nBot Mo.lu1 Mo.lv1 Mo.lu2 Mo.lv2 topCode botCode
      (cols ((bimods[S.atomIdx]!.toTE).orient S.tau).lu1)
      (cols ((bimods[S.atomIdx]!.toTE).orient S.tau).lv1)
      (cols ((bimods[S.atomIdx]!.toTE).orient S.tau).lu2)
      (cols ((bimods[S.atomIdx]!.toTE).orient S.tau).lv2) = true := by
  rw [FastTangleBridge.BimodAtomSpec_orient_toTE] at htP hbP hV ⊢
  unfold checkMarkedBimodSpec at hSpec
  cases htr : traceMarkedProg S.prog with
  | none => simp [htr] at hSpec
  | some fe =>
    rcases fe with ⟨forg, edges⟩
    rw [htr] at hSpec
    dsimp only [FastTangleExec.BimodAtomSpec.toTE] at hSpec htP hbP ⊢
    repeat rw [Bool.and_eq_true] at hSpec
    repeat rw [and_assoc] at hSpec
    rcases hSpec with ⟨_, _, _, htsz, hbsz, hisz, hu1, hv1, hu2, hv2, hadj_wf, hqsz, hrsz_rep,
      hq_lt, hrep_ok, heqT_ok, heqB_ok, heqI_ok, hreach_all, hed_lt, _, hcov_q, _, hconv⟩
    replace htsz := of_decide_eq_true htsz
    replace hbsz := of_decide_eq_true hbsz
    replace hisz := of_decide_eq_true hisz
    replace hu1 := of_decide_eq_true hu1
    replace hv1 := of_decide_eq_true hv1
    replace hu2 := of_decide_eq_true hu2
    replace hv2 := of_decide_eq_true hv2
    replace hqsz := beq_iff_eq.1 hqsz
    replace hrsz_rep := beq_iff_eq.1 hrsz_rep
    set Mo := (bimods[S.atomIdx]!).orient S.tau
    set m := Mo.mLocal
    set nT := Mo.nTop
    set nB := Mo.nBot
    set tot := m + nT + nB
    let topAdjL := Mo.topAdj.toList.map Array.toList
    let botAdjL := Mo.botAdj.toList.map Array.toList
    let intAdjL := Mo.intAdj.toList.map Array.toList
    let portQs := [S.qMap[Mo.lu1]!, S.qMap[Mo.lv1]!, S.qMap[Mo.lu2]!, S.qMap[Mo.lv2]!] ++
      (List.range (nT + nB)).map (fun s => S.qMap[m + s]!)
    let preCol : Nat → Color4 := fun v =>
      if v < m then cols v
      else if v < m + nT then FastTangleExec.colFin topCode (v - m)
      else FastTangleExec.colFin botCode (v - (m + nT))
    have hAdj : ∀ u v, u < tot → v < tot → bimodEqAdj m nT S.eqT S.eqB S.eqI u v = true → preCol u = preCol v := by
      intro u v hu hv hadj
      unfold bimodEqAdj at hadj
      simp only [Bool.or_eq_true, Bool.and_eq_true, Nat.blt_eq, Nat.ble_eq] at hadj
      rcases hadj with (((⟨⟨⟨hum, hmv⟩, hvmt⟩, hmem⟩ | ⟨⟨⟨hmu, humt⟩, hvm⟩, hmem⟩) |
        ⟨⟨hum, hmtv⟩, hmem⟩) | ⟨⟨hmtu, hvm⟩, hmem⟩) | ⟨⟨hum, hvm⟩, hmem⟩
      · have hok := List.all_eq_true.1 heqT_ok (v - m, u) (List.contains_iff_mem.1 hmem)
        simp only [Bool.and_eq_true, Nat.blt_eq] at hok
        have hget : topAdjL.getD u [] = (Mo.topAdj[u]'(by omega)).toList := by
          rw [list_getD_eq_getElem topAdjL u [] (by simp [topAdjL]; omega)]; simp [topAdjL]
        have ht_in : (v - m) ∈ Mo.toTE.topAdj[u]! := by
          dsimp [FastTangleExec.BimodAtomSpec.toTE]
          rw [getElem!_pos _ u (by omega), ← Array.mem_toList_iff, ← hget]
          exact List.contains_iff_mem.1 hok.1.2
        have heq_col := (hV.1 u hum (v - m) ht_in).1 hmem
        have hnlt : ¬ (v < m) := by omega
        dsimp [preCol]; rw [ite_eq_left hum, ite_eq_right hnlt, ite_eq_left hvmt]; exact heq_col.symm
      · have hok := List.all_eq_true.1 heqT_ok (u - m, v) (List.contains_iff_mem.1 hmem)
        simp only [Bool.and_eq_true, Nat.blt_eq] at hok
        have hget : topAdjL.getD v [] = (Mo.topAdj[v]'(by omega)).toList := by
          rw [list_getD_eq_getElem topAdjL v [] (by simp [topAdjL]; omega)]; simp [topAdjL]
        have ht_in : (u - m) ∈ Mo.toTE.topAdj[v]! := by
          dsimp [FastTangleExec.BimodAtomSpec.toTE]
          rw [getElem!_pos _ v (by omega), ← Array.mem_toList_iff, ← hget]
          exact List.contains_iff_mem.1 hok.1.2
        have heq_col := (hV.1 v hvm (u - m) ht_in).1 hmem
        have hnlt : ¬ (u < m) := by omega
        dsimp [preCol]; rw [ite_eq_right hnlt, ite_eq_left humt, ite_eq_left hvm]; exact heq_col
      · have hok := List.all_eq_true.1 heqB_ok (v - (m + nT), u) (List.contains_iff_mem.1 hmem)
        simp only [Bool.and_eq_true, Nat.blt_eq] at hok
        have hget : botAdjL.getD u [] = (Mo.botAdj[u]'(by omega)).toList := by
          rw [list_getD_eq_getElem botAdjL u [] (by simp [botAdjL]; omega)]; simp [botAdjL]
        have ht_in : (v - (m + nT)) ∈ Mo.toTE.botAdj[u]! := by
          dsimp [FastTangleExec.BimodAtomSpec.toTE]
          rw [getElem!_pos _ u (by omega), ← Array.mem_toList_iff, ← hget]
          exact List.contains_iff_mem.1 hok.1.2
        have heq_col := (hV.2.1 u hum (v - (m + nT)) ht_in).1 hmem
        have hn1 : ¬ (v < m) := by omega
        have hn2 : ¬ (v < m + nT) := by omega
        dsimp [preCol]; rw [ite_eq_left hum, ite_eq_right hn1, ite_eq_right hn2]; exact heq_col.symm
      · have hok := List.all_eq_true.1 heqB_ok (u - (m + nT), v) (List.contains_iff_mem.1 hmem)
        simp only [Bool.and_eq_true, Nat.blt_eq] at hok
        have hget : botAdjL.getD v [] = (Mo.botAdj[v]'(by omega)).toList := by
          rw [list_getD_eq_getElem botAdjL v [] (by simp [botAdjL]; omega)]; simp [botAdjL]
        have ht_in : (u - (m + nT)) ∈ Mo.toTE.botAdj[v]! := by
          dsimp [FastTangleExec.BimodAtomSpec.toTE]
          rw [getElem!_pos _ v (by omega), ← Array.mem_toList_iff, ← hget]
          exact List.contains_iff_mem.1 hok.1.2
        have heq_col := (hV.2.1 v hvm (u - (m + nT)) ht_in).1 hmem
        have hn1 : ¬ (u < m) := by omega
        have hn2 : ¬ (u < m + nT) := by omega
        dsimp [preCol]; rw [ite_eq_right hn1, ite_eq_right hn2, ite_eq_left hvm]; exact heq_col
      · dsimp [preCol]; rw [ite_eq_left hum, ite_eq_left hvm]
        rcases hmem with h1 | h2
        · have hok := List.all_eq_true.1 heqI_ok (u, v) (List.contains_iff_mem.1 h1)
          simp only [Bool.and_eq_true, Bool.or_eq_true, Nat.blt_eq] at hok
          rcases hok.1.2 with ⟨huv, hin⟩ | ⟨hvu, hin⟩
          · have hget : intAdjL.getD v [] = (Mo.intAdj[v]'(by omega)).toList := by
              rw [list_getD_eq_getElem intAdjL v [] (by simp [intAdjL]; omega)]; simp [intAdjL]
            have hu_in : u ∈ Mo.toTE.intAdj[v]! := by
              dsimp [FastTangleExec.BimodAtomSpec.toTE]
              rw [getElem!_pos _ v (by omega), ← Array.mem_toList_iff, ← hget]
              exact List.contains_iff_mem.1 hin
            exact (hV.2.2 v hvm u hu_in huv).1 (Bool.or_eq_true_iff.2 (Or.inl h1))
          · have hget : intAdjL.getD u [] = (Mo.intAdj[u]'(by omega)).toList := by
              rw [list_getD_eq_getElem intAdjL u [] (by simp [intAdjL]; omega)]; simp [intAdjL]
            have hv_in : v ∈ Mo.toTE.intAdj[u]! := by
              dsimp [FastTangleExec.BimodAtomSpec.toTE]
              rw [getElem!_pos _ u (by omega), ← Array.mem_toList_iff, ← hget]
              exact List.contains_iff_mem.1 hin
            exact ((hV.2.2 u hum v hv_in hvu).1 (Bool.or_eq_true_iff.2 (Or.inr h1))).symm
        · have hok := List.all_eq_true.1 heqI_ok (v, u) (List.contains_iff_mem.1 h2)
          simp only [Bool.and_eq_true, Bool.or_eq_true, Nat.blt_eq] at hok
          rcases hok.1.2 with ⟨hvu, hin⟩ | ⟨huv, hin⟩
          · have hget : intAdjL.getD u [] = (Mo.intAdj[u]'(by omega)).toList := by
              rw [list_getD_eq_getElem intAdjL u [] (by simp [intAdjL]; omega)]; simp [intAdjL]
            have hv_in : v ∈ Mo.toTE.intAdj[u]! := by
              dsimp [FastTangleExec.BimodAtomSpec.toTE]
              rw [getElem!_pos _ u (by omega), ← Array.mem_toList_iff, ← hget]
              exact List.contains_iff_mem.1 hin
            exact ((hV.2.2 u hum v hv_in hvu).1 (Bool.or_eq_true_iff.2 (Or.inl h2))).symm
          · have hget : intAdjL.getD v [] = (Mo.intAdj[v]'(by omega)).toList := by
              rw [list_getD_eq_getElem intAdjL v [] (by simp [intAdjL]; omega)]; simp [intAdjL]
            have hu_in : u ∈ Mo.toTE.intAdj[v]! := by
              dsimp [FastTangleExec.BimodAtomSpec.toTE]
              rw [getElem!_pos _ v (by omega), ← Array.mem_toList_iff, ← hget]
              exact List.contains_iff_mem.1 hin
            exact (hV.2.2 v hvm u hu_in huv).1 (Bool.or_eq_true_iff.2 (Or.inr h2))
    let qCol : Nat → Color4 := fun q => preCol (S.repMap[q]!)
    have hqCol_eq : ∀ v < tot, qCol (S.qMap[v]!) = preCol v := by
      intro v hv
      have hqv : S.qMap[v]! < S.nQ := blt_iff.1 (List.all_eq_true.1 hq_lt v (List.mem_range.2 hv))
      have hrv := List.all_eq_true.1 hrep_ok (S.qMap[v]!) (List.mem_range.2 hqv)
      simp only [Bool.and_eq_true, Nat.blt_eq] at hrv
      have hrch := List.all_eq_true.1 hreach_all v (List.mem_range.2 hv)
      exact (eqReachFuel_preserves (bimodEqAdj m nT S.eqT S.eqB S.eqI) tot preCol hAdj tot v _ hv hrv.1 hrch).symm
    set ports := markedBimodPortPairs S m nT nB Mo.lu1 Mo.lv1 Mo.lu2 Mo.lv2 topCode botCode
      (cols Mo.lu1) (cols Mo.lv1) (cols Mo.lu2) (cols Mo.lv2)
    have hrange_add : ∀ k, List.range (nT + k) = List.range nT ++ (List.range k).map (nT + ·) := by
      intro k; induction k with
      | zero => simp
      | succ k ih => rw [Nat.add_succ, List.range_succ, List.range_succ, List.map_append, List.map_singleton, ih, List.append_assoc]
    have hports_map : ports = portQs.map (fun q => (q, qCol q)) := by
      unfold ports markedBimodPortPairs portQs
      rw [List.append_assoc, hrange_add nB, List.map_append, List.map_map, List.map_append]
      congr 1
      · simp only [List.map_cons, List.map_nil, hqCol_eq Mo.lu1 (by omega), hqCol_eq Mo.lv1 (by omega),
          hqCol_eq Mo.lu2 (by omega), hqCol_eq Mo.lv2 (by omega), preCol,
          ite_eq_left hu1, ite_eq_left hv1, ite_eq_left hu2, ite_eq_left hv2]
      · congr 1
        · apply List.map_congr_left
          intro s hs
          have hs_lt := List.mem_range.1 hs
          simp only [Function.comp_apply, hqCol_eq (m + s) (by omega), preCol]
          have hn1 : ¬ (m + s < m) := by omega
          have hl2 : m + s < m + nT := by omega
          simp [hn1, hl2]
        · rw [List.map_map]
          apply List.map_congr_left
          intro s hs
          have hs_lt := List.mem_range.1 hs
          have hidx_eq : m + (nT + s) = m + nT + s := by omega
          simp only [Function.comp_apply, hidx_eq, hqCol_eq (m + nT + s) (by omega), preCol]
          have hn1 : ¬ (m + nT + s < m) := by omega
          have hn2 : ¬ (m + nT + s < m + nT) := by omega
          simp [hn1, hn2]
    have hCons : portsConsistent ports = true := by
      rw [hports_map]; exact portsConsistent_of_fn qCol portQs
    obtain ⟨_, _, htr_iff⟩ := traceMarkedProg_iff S.prog htr
    unfold evalMarkedBimodK3
    simp only [Bool.and_eq_true, SingleRuleK3.evalK3Prog_iff_validColoring, htr_iff]
    refine ⟨hCons, existForg_intro S.nQ forg (portLookup ports) qCol ?_ ?_ ?_⟩
    · intro q hq hnf
      have hcov := List.all_eq_true.1 hcov_q q (List.mem_range.2 hq)
      rw [hnf, Bool.or_false] at hcov
      have hmem : (q, qCol q) ∈ ports := by
        rw [hports_map]; exact List.mem_map.2 ⟨q, List.contains_iff_mem.1 hcov, rfl⟩
      exact portLookup_of_consistent hCons hmem
    · intro c1 c2 hc
      simp only [EdgesProper]
      refine forall₂_congr fun ⟨u, v⟩ he => ?_
      have hub := List.all_eq_true.1 hed_lt (u, v) he
      simp only [Bool.and_eq_true, Nat.blt_eq] at hub
      rw [hc u hub.1, hc v hub.2]
    · intro ⟨u, v⟩ he
      dsimp only
      have hce := List.all_eq_true.1 hconv (u, v) he
      dsimp only at hce
      simp only [Bool.or_eq_true, Bool.and_eq_true, Bool.not_eq_true', List.any_eq_true,
        List.mem_range, Nat.blt_eq, beq_iff_eq, and_assoc] at hce
      rcases hce with (⟨x, hx, ((⟨t, ht_mem, hneqT, huv⟩ | ⟨t, ht_mem, hneqB, huv⟩) |
        ⟨y, hy_mem, hyx, hneqI1, hneqI2, huv⟩)⟩ | ⟨s, hs, huv⟩) | ⟨s, hs, huv⟩
      · have hwf_x := List.all_eq_true.1 hadj_wf x (List.mem_range.2 hx)
        simp only [Bool.and_eq_true] at hwf_x
        have ht_lt : t < nT := blt_iff.1 (List.all_eq_true.1 hwf_x.1.1 t ht_mem)
        have hget : topAdjL.getD x [] = (Mo.topAdj[x]'(by omega)).toList := by
          rw [list_getD_eq_getElem topAdjL x [] (by simp [topAdjL]; omega)]; simp [topAdjL]
        have ht_in : t ∈ Mo.toTE.topAdj[x]! := by
          dsimp [FastTangleExec.BimodAtomSpec.toTE]
          rw [getElem!_pos _ x (by omega), ← Array.mem_toList_iff, ← hget]; exact ht_mem
        have hne := (hV.1 x hx t ht_in).2 hneqT
        have hqx : qCol (S.qMap[x]!) = cols x := by
          rw [hqCol_eq x (by omega)]; dsimp [preCol]; exact ite_eq_left hx
        have hqt : qCol (S.qMap[m + t]!) = TangleEngine.colFin topCode t := by
          rw [hqCol_eq (m + t) (by omega)]; dsimp [preCol]
          have hn1 : ¬ (m + t < m) := by omega
          have hl2 : m + t < m + nT := by omega
          rw [ite_eq_right hn1, ite_eq_left hl2, Nat.add_sub_cancel_left]; rfl
        rcases huv with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
        · rw [hqx, hqt]; exact hne.symm
        · rw [hqt, hqx]; exact hne
      · have hwf_x := List.all_eq_true.1 hadj_wf x (List.mem_range.2 hx)
        simp only [Bool.and_eq_true] at hwf_x
        have ht_lt : t < nB := blt_iff.1 (List.all_eq_true.1 hwf_x.1.2 t ht_mem)
        have hget : botAdjL.getD x [] = (Mo.botAdj[x]'(by omega)).toList := by
          rw [list_getD_eq_getElem botAdjL x [] (by simp [botAdjL]; omega)]; simp [botAdjL]
        have ht_in : t ∈ Mo.toTE.botAdj[x]! := by
          dsimp [FastTangleExec.BimodAtomSpec.toTE]
          rw [getElem!_pos _ x (by omega), ← Array.mem_toList_iff, ← hget]; exact ht_mem
        have hne := (hV.2.1 x hx t ht_in).2 hneqB
        have hqx : qCol (S.qMap[x]!) = cols x := by
          rw [hqCol_eq x (by omega)]; dsimp [preCol]; exact ite_eq_left hx
        have hqt : qCol (S.qMap[m + nT + t]!) = TangleEngine.colFin botCode t := by
          rw [hqCol_eq (m + nT + t) (by omega)]; dsimp [preCol]
          have hn1 : ¬ (m + nT + t < m) := by omega
          have hn2 : ¬ (m + nT + t < m + nT) := by omega
          rw [ite_eq_right hn1, ite_eq_right hn2, Nat.add_sub_cancel_left]; rfl
        rcases huv with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
        · rw [hqx, hqt]; exact hne.symm
        · rw [hqt, hqx]; exact hne
      · have hwf_x := List.all_eq_true.1 hadj_wf x (List.mem_range.2 hx)
        simp only [Bool.and_eq_true] at hwf_x
        have hy_lt : y < m := blt_iff.1 (List.all_eq_true.1 hwf_x.2 y hy_mem)
        have hget : intAdjL.getD x [] = (Mo.intAdj[x]'(by omega)).toList := by
          rw [list_getD_eq_getElem intAdjL x [] (by simp [intAdjL]; omega)]; simp [intAdjL]
        have hy_in : y ∈ Mo.toTE.intAdj[x]! := by
          dsimp [FastTangleExec.BimodAtomSpec.toTE]
          rw [getElem!_pos _ x (by omega), ← Array.mem_toList_iff, ← hget]; exact hy_mem
        have hne := (hV.2.2 x hx y hy_in hyx).2 (Bool.or_eq_false_iff.2 ⟨hneqI1, hneqI2⟩)
        have hqx : qCol (S.qMap[x]!) = cols x := by
          rw [hqCol_eq x (by omega)]; dsimp [preCol]; exact ite_eq_left hx
        have hqy : qCol (S.qMap[y]!) = cols y := by
          rw [hqCol_eq y (by omega)]; dsimp [preCol]; exact ite_eq_left hy_lt
        rcases huv with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
        · rw [hqy, hqx]; exact hne
        · rw [hqx, hqy]; exact hne.symm
      · simp only [TangleEngine.isProperOpenArc, List.all_eq_true, List.mem_range, bne_iff_ne] at htP
        have hne_val := htP s hs
        have hqs : qCol (S.qMap[m + s]!) = FastTangleExec.colFin topCode s := by
          rw [hqCol_eq (m + s) (by omega)]; dsimp [preCol]
          have hn1 : ¬ (m + s < m) := by omega
          have hl2 : m + s < m + nT := by omega
          rw [ite_eq_right hn1, ite_eq_left hl2, Nat.add_sub_cancel_left]
        have hqs1 : qCol (S.qMap[m + s + 1]!) = FastTangleExec.colFin topCode (s + 1) := by
          have heq_idx : m + s + 1 = m + (s + 1) := by omega
          rw [heq_idx, hqCol_eq (m + (s + 1)) (by omega)]; dsimp [preCol]
          have hn1 : ¬ (m + (s + 1) < m) := by omega
          have hl2 : m + (s + 1) < m + nT := by omega
          rw [ite_eq_right hn1, ite_eq_left hl2, Nat.add_sub_cancel_left]
        rcases huv with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
        · rw [hqs, hqs1]; exact fun he => hne_val (congrArg Fin.val he)
        · rw [hqs1, hqs]; exact fun he => hne_val (congrArg Fin.val he.symm)
      · simp only [TangleEngine.isProperOpenArc, List.all_eq_true, List.mem_range, bne_iff_ne] at hbP
        have hne_val := hbP s hs
        have hqs : qCol (S.qMap[m + nT + s]!) = FastTangleExec.colFin botCode s := by
          rw [hqCol_eq (m + nT + s) (by omega)]; dsimp [preCol]
          have hn1 : ¬ (m + nT + s < m) := by omega
          have hn2 : ¬ (m + nT + s < m + nT) := by omega
          rw [ite_eq_right hn1, ite_eq_right hn2, Nat.add_sub_cancel_left]
        have hqs1 : qCol (S.qMap[m + nT + s + 1]!) = FastTangleExec.colFin botCode (s + 1) := by
          have heq_idx : m + nT + s + 1 = m + nT + (s + 1) := by omega
          rw [heq_idx, hqCol_eq (m + nT + (s + 1)) (by omega)]; dsimp [preCol]
          have hn1 : ¬ (m + nT + (s + 1) < m) := by omega
          have hn2 : ¬ (m + nT + (s + 1) < m + nT) := by omega
          rw [ite_eq_right hn1, ite_eq_right hn2, Nat.add_sub_cancel_left]
        rcases huv with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
        · rw [hqs, hqs1]; exact fun he => hne_val (congrArg Fin.val he)
        · rw [hqs1, hqs]; exact fun he => hne_val (congrArg Fin.val he.symm)

theorem evalMarkedCapSlotK3_sound {caps : Array FastTangleExec.CapAtomSpec}
    {mCaps : Array MarkedCapK3Spec} {atomIdx : Nat} {tau : Bool}
    {eqR eqI : List (Nat × Nat)} {arcCode : Nat} {cu cv : TangleEngine.Col4}
    (hValid : TangleEngine.checkCapAtomValid (caps[atomIdx]!.toTE) = true)
    (hMValid : mCaps.toList.all (checkMarkedCapSpec caps) = true)
    (hHit : evalMarkedCapSlotK3 caps mCaps atomIdx tau eqR eqI arcCode cu cv = true) :
    ∃ cols : Nat → TangleEngine.Col4,
      cols ((caps[atomIdx]!.toTE).orient tau).poleU = cu ∧
      cols ((caps[atomIdx]!.toTE).orient tau).poleV = cv ∧
      TangleEngine.CapValidCol ((caps[atomIdx]!.toTE).orient tau) eqR eqI arcCode cols := by
  unfold evalMarkedCapSlotK3 at hHit
  dsimp only at hHit
  by_cases hem : (eqR.isEmpty && eqI.isEmpty) = true
  · rw [ite_eq_left hem] at hHit
    simp only [Bool.and_eq_true, List.isEmpty_iff] at hem
    rcases hem with ⟨rfl, rfl⟩
    exact TangleEngine.lookupCapOp_sound _ hValid tau arcCode cu cv hHit
  · rw [ite_eq_right hem] at hHit
    cases hf : findMarkedCapSpec? mCaps atomIdx tau eqR eqI with
    | none => rw [hf] at hHit; cases hHit
    | some S =>
        rw [hf] at hHit; dsimp only at hHit
        have hmem := List.mem_of_find?_eq_some hf
        have hpred := List.find?_some hf
        simp only [Bool.and_eq_true, beq_iff_eq] at hpred
        rcases hpred with ⟨⟨⟨hidx, htau⟩, heqR⟩, heqI⟩
        subst hidx; subst htau; subst heqR; subst heqI
        exact markedCapSpec_sound (List.all_eq_true.1 hMValid S hmem) arcCode cu cv hHit

theorem evalMarkedCapSlotK3_complete {caps : Array FastTangleExec.CapAtomSpec}
    {mCaps : Array MarkedCapK3Spec} {atomIdx : Nat} {tau : Bool}
    {eqR eqI : List (Nat × Nat)} {arcCode : Nat}
    (hValid : TangleEngine.checkCapAtomValid (caps[atomIdx]!.toTE) = true)
    (hMValid : mCaps.toList.all (checkMarkedCapSpec caps) = true)
    (hSlot : checkCapSlotInK3Dict mCaps atomIdx tau eqR eqI = true)
    (hProp : TangleEngine.isProperOpenArc ((caps[atomIdx]!.toTE).orient tau).nRing arcCode = true)
    (cols : Nat → TangleEngine.Col4)
    (hV : TangleEngine.CapValidCol ((caps[atomIdx]!.toTE).orient tau) eqR eqI arcCode cols) :
    evalMarkedCapSlotK3 caps mCaps atomIdx tau eqR eqI arcCode
      (cols ((caps[atomIdx]!.toTE).orient tau).poleU)
      (cols ((caps[atomIdx]!.toTE).orient tau).poleV) = true := by
  unfold evalMarkedCapSlotK3
  dsimp only
  cases hem : (eqR.isEmpty && eqI.isEmpty)
  · simp only [Bool.false_eq_true, ↓reduceIte]
    unfold checkCapSlotInK3Dict at hSlot
    rw [hem, Bool.false_or, Option.isSome_iff_exists] at hSlot
    obtain ⟨S, hf⟩ := hSlot
    rw [hf]; dsimp only
    have hmem := List.mem_of_find?_eq_some hf
    have hpred := List.find?_some hf
    simp only [Bool.and_eq_true, beq_iff_eq] at hpred
    rcases hpred with ⟨⟨⟨hidx, htau⟩, heqR⟩, heqI⟩
    subst hidx; subst htau; subst heqR; subst heqI
    exact markedCapSpec_complete (List.all_eq_true.1 hMValid S hmem) arcCode hProp cols hV
  · simp only [↓reduceIte]
    simp only [Bool.and_eq_true, List.isEmpty_iff] at hem
    rcases hem with ⟨rfl, rfl⟩
    have hn : ((caps[atomIdx]!.toTE).orient tau).nRing = (caps[atomIdx]!.toTE).nRing := by
      cases tau <;> simp [TangleEngine.CapAtomSpec.orient]
    rw [hn] at hProp
    exact TangleEngine.lookupCapOp_complete _ hValid tau arcCode hProp cols hV

theorem evalMarkedBimodSlotK3_sound {bimods : Array FastTangleExec.BimodAtomSpec}
    {mBimods : Array MarkedBimodK3Spec} {atomIdx : Nat} {tau : Bool}
    {eqT eqB eqI : List (Nat × Nat)} {topCode botCode : Nat}
    {cu1 cv1 cu2 cv2 : TangleEngine.Col4}
    (hValid : TangleEngine.checkBimodAtomValid (bimods[atomIdx]!.toTE) = true)
    (hMValid : mBimods.toList.all (checkMarkedBimodSpec bimods) = true)
    (hHit : evalMarkedBimodSlotK3 bimods mBimods atomIdx tau eqT eqB eqI topCode botCode cu1 cv1 cu2 cv2 = true) :
    ∃ cols : Nat → TangleEngine.Col4,
      cols ((bimods[atomIdx]!.toTE).orient tau).lu1 = cu1 ∧
      cols ((bimods[atomIdx]!.toTE).orient tau).lv1 = cv1 ∧
      cols ((bimods[atomIdx]!.toTE).orient tau).lu2 = cu2 ∧
      cols ((bimods[atomIdx]!.toTE).orient tau).lv2 = cv2 ∧
      TangleEngine.BimodValidCol ((bimods[atomIdx]!.toTE).orient tau) eqT eqB eqI topCode botCode cols := by
  unfold evalMarkedBimodSlotK3 at hHit
  dsimp only at hHit
  by_cases hem : (eqT.isEmpty && eqB.isEmpty && eqI.isEmpty) = true
  · rw [ite_eq_left hem] at hHit
    simp only [Bool.and_eq_true, List.isEmpty_iff, and_assoc] at hem
    rcases hem with ⟨rfl, rfl, rfl⟩
    exact TangleEngine.lookupBimodOp_sound _ hValid tau topCode botCode cu1 cv1 cu2 cv2 hHit
  · rw [ite_eq_right hem] at hHit
    cases hf : findMarkedBimodSpec? mBimods atomIdx tau eqT eqB eqI with
    | none => rw [hf] at hHit; cases hHit
    | some S =>
        rw [hf] at hHit; dsimp only at hHit
        have hmem := List.mem_of_find?_eq_some hf
        have hpred := List.find?_some hf
        simp only [Bool.and_eq_true, beq_iff_eq] at hpred
        rcases hpred with ⟨⟨⟨⟨hidx, htau⟩, heqT⟩, heqB⟩, heqI⟩
        subst hidx; subst htau; subst heqT; subst heqB; subst heqI
        exact markedBimodSpec_sound (List.all_eq_true.1 hMValid S hmem) topCode botCode cu1 cv1 cu2 cv2 hHit

theorem evalMarkedBimodSlotK3_complete {bimods : Array FastTangleExec.BimodAtomSpec}
    {mBimods : Array MarkedBimodK3Spec} {atomIdx : Nat} {tau : Bool}
    {eqT eqB eqI : List (Nat × Nat)} {topCode botCode : Nat}
    (hValid : TangleEngine.checkBimodAtomValid (bimods[atomIdx]!.toTE) = true)
    (hMValid : mBimods.toList.all (checkMarkedBimodSpec bimods) = true)
    (hSlot : checkBimodSlotInK3Dict mBimods atomIdx tau eqT eqB eqI = true)
    (htP : TangleEngine.isProperOpenArc ((bimods[atomIdx]!.toTE).orient tau).nTop topCode = true)
    (hbP : TangleEngine.isProperOpenArc ((bimods[atomIdx]!.toTE).orient tau).nBot botCode = true)
    (cols : Nat → TangleEngine.Col4)
    (hV : TangleEngine.BimodValidCol ((bimods[atomIdx]!.toTE).orient tau) eqT eqB eqI topCode botCode cols) :
    evalMarkedBimodSlotK3 bimods mBimods atomIdx tau eqT eqB eqI topCode botCode
      (cols ((bimods[atomIdx]!.toTE).orient tau).lu1)
      (cols ((bimods[atomIdx]!.toTE).orient tau).lv1)
      (cols ((bimods[atomIdx]!.toTE).orient tau).lu2)
      (cols ((bimods[atomIdx]!.toTE).orient tau).lv2) = true := by
  unfold evalMarkedBimodSlotK3
  dsimp only
  cases hem : (eqT.isEmpty && eqB.isEmpty && eqI.isEmpty)
  · simp only [Bool.false_eq_true, ↓reduceIte]
    unfold checkBimodSlotInK3Dict at hSlot
    rw [hem, Bool.false_or, Option.isSome_iff_exists] at hSlot
    obtain ⟨S, hf⟩ := hSlot
    rw [hf]; dsimp only
    have hmem := List.mem_of_find?_eq_some hf
    have hpred := List.find?_some hf
    simp only [Bool.and_eq_true, beq_iff_eq] at hpred
    rcases hpred with ⟨⟨⟨⟨hidx, htau⟩, heqT⟩, heqB⟩, heqI⟩
    subst hidx; subst htau; subst heqT; subst heqB; subst heqI
    exact markedBimodSpec_complete (List.all_eq_true.1 hMValid S hmem) topCode botCode htP hbP cols hV
  · simp only [↓reduceIte]
    simp only [Bool.and_eq_true, List.isEmpty_iff, and_assoc] at hem
    rcases hem with ⟨rfl, rfl, rfl⟩
    exact TangleEngine.lookupBimodOp_complete _ hValid tau topCode botCode htP hbP cols hV

end K3SynthMarked200
