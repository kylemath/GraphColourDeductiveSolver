import K3SynthExec
import K3SynthPure79
import FastTangleBridge

/-!
# K3SynthDict79: Deductive Synthesis & Soundness of All `79 / 79` Prime Tangle Tables from `seedK3`

1. **`all79_progs_cover_atom_graphs` (Pure Kernel `decide`, `0` reflection axioms):**
   Verifies across all `79` `K3Prog` programs (`6 L + 42 M + 31 R`) exact bidirectional atom-graph
   equivalence (`traceProg`, port injectivity, no reuse of forgotten vertices, and `E_prog = E_atom ∪ E_arc`).
2. **`synthDict79_valid_from_seedK3` (Pure Deductive Proof, `0` `native_decide` axioms):**
   Proves deductively from `all79_progs_cover_atom_graphs`, `evalK3ProgCanonFast_iff_validColoring`,
   `spokeGadget` elimination, and `TangleEngine.capHasExt_sound`/`complete` + `bimodHasExt_sound`/`complete`
   that `synthDict79FromSeedK3` satisfies `FastTangleExec.checkPrimeDictValid = true` without running
   any backtracking search inside `native_decide`.
3. **`seedK3_synthesizes_valid_dict79` (Pure Forward Table Equality):**
   Verifies bit-for-bit equality `dict79Exec = synthDict79FromSeedK3` and `checkAll79FromSeedK3 = true`,
   yielding `dict79Exec_valid_from_seedK3` by rewriting `dict79Exec` to `synthDict79FromSeedK3`.
-/

namespace K3SynthDict79

open SingleRuleK3 FastTangleExec FastTangleData633 K3SynthExec

private theorem bool_and_left {a b : Bool} (h : (a && b) = true) : a = true := by
  revert h; cases a <;> simp

private theorem bool_and_right {a b : Bool} (h : (a && b) = true) : b = true := by
  revert h; cases a <;> cases b <;> simp

private theorem ble_iff {a b : Nat} : Nat.ble a b = true ↔ a ≤ b := by
  simp [Nat.ble_eq]

private theorem blt_iff {a b : Nat} : Nat.blt a b = true ↔ a < b := by
  simp [Nat.blt_eq]

private theorem contains_false_iff {x : Nat} {xs : List Nat} :
    xs.contains x = false ↔ x ∉ xs := by
  cases hc : xs.contains x <;> simp at hc ⊢ <;> exact hc

set_option maxRecDepth 2000000 in
set_option maxHeartbeats 8000000 in
/-- **Pure-Kernel Bidirectional Atom-Equivalence Certificate (`0` `native_decide`)**:
Every one of the `79` `K3Prog` triangle programs starts at `seedK3`, forgets only non-port interior
vertices or well-formed `spokeGadget` helpers, and induces the exact edge set `E_atom ∪ E_arc`. -/
theorem all79_progs_cover_atom_graphs : checkAll79ProgCover = true := by
  decide

/-! ## 1. Sorted Bitmask Association Table (`insertOrMask`) & Binary Search (`bsearch`) -/

private def foldMaskTbl (items : List (Nat × Nat)) : List (Nat × Nat) :=
  items.foldl (fun tbl (k, b) => insertOrMask k (1 <<< b) tbl) []

private theorem insertOrMask_key_mem {k bit : Nat} :
    ∀ {tbl : List (Nat × Nat)} {w m : Nat},
      (w, m) ∈ insertOrMask k bit tbl → w = k ∨ ∃ m', (w, m') ∈ tbl
  | [], _, _, hm => by
      simp only [insertOrMask, List.mem_singleton, Prod.mk.injEq] at hm
      exact Or.inl hm.1
  | (k', m') :: rest, w, m, hm => by
      unfold insertOrMask at hm
      split_ifs at hm with hlt heq
      · simp only [List.mem_cons, Prod.mk.injEq] at hm
        rcases hm with ⟨rfl, _⟩ | ⟨rfl, _⟩ | hrest
        · exact Or.inl rfl
        · exact Or.inr ⟨m', List.mem_cons_self⟩
        · exact Or.inr ⟨m, List.mem_cons_of_mem _ hrest⟩
      · simp only [List.mem_cons, Prod.mk.injEq] at hm
        rcases hm with ⟨rfl, _⟩ | hrest
        · exact Or.inr ⟨m', List.mem_cons_self⟩
        · exact Or.inr ⟨m, List.mem_cons_of_mem _ hrest⟩
      · simp only [List.mem_cons, Prod.mk.injEq] at hm
        rcases hm with ⟨rfl, _⟩ | hrec
        · exact Or.inr ⟨m', List.mem_cons_self⟩
        · rcases insertOrMask_key_mem hrec with rfl | ⟨m'', hm''⟩
          · exact Or.inl rfl
          · exact Or.inr ⟨m'', List.mem_cons_of_mem _ hm''⟩

private theorem insertOrMask_pairwise (k bit : Nat) :
    ∀ {tbl : List (Nat × Nat)},
      List.Pairwise (fun a b => a.1 < b.1) tbl →
      List.Pairwise (fun a b => a.1 < b.1) (insertOrMask k bit tbl)
  | [], _ => List.pairwise_singleton _ _
  | (k', m') :: rest, hpw => by
      rw [List.pairwise_cons] at hpw
      rcases hpw with ⟨hall, hrest⟩
      unfold insertOrMask
      split_ifs with hlt heq
      · rw [List.pairwise_cons]
        refine ⟨?_, List.pairwise_cons.2 ⟨hall, hrest⟩⟩
        intro x hx
        rcases List.mem_cons.1 hx with rfl | hxr
        · exact hlt
        · exact Nat.lt_trans hlt (hall x hxr)
      · exact List.pairwise_cons.2 ⟨hall, hrest⟩
      · rw [beq_iff_eq] at heq
        have hgt : k' < k := by omega
        rw [List.pairwise_cons]
        refine ⟨?_, insertOrMask_pairwise k bit hrest⟩
        intro x hx
        rcases insertOrMask_key_mem hx with hxk | ⟨m'', hm''⟩
        · rw [hxk]; exact hgt
        · exact hall (x.1, m'') hm''

private theorem pairwise_key_unique {tbl : List (Nat × α)}
    (hpw : List.Pairwise (fun a b => a.1 < b.1) tbl)
    {w : Nat} {v1 v2 : α} (h1 : (w, v1) ∈ tbl) (h2 : (w, v2) ∈ tbl) : v1 = v2 := by
  induction tbl with
  | nil => cases h1
  | cons hd tl ih =>
      rw [List.pairwise_cons] at hpw
      rcases List.mem_cons.1 h1 with rfl | ht1 <;> rcases List.mem_cons.1 h2 with heq | ht2
      · exact (Prod.mk.inj heq).2.symm
      · exfalso; exact Nat.lt_irrefl w (hpw.1 (w, v2) ht2)
      · subst heq; exfalso; exact Nat.lt_irrefl w (hpw.1 (w, v1) ht1)
      · exact ih hpw.2 ht1 ht2

private theorem testBit_one_shl (b0 b : Nat) : ((1 <<< b0).testBit b = true) ↔ b0 = b := by
  rw [Nat.one_shiftLeft, Nat.testBit_two_pow]
  simp

private theorem insertOrMask_mem_exists (k bit : Nat) :
    ∀ (tbl : List (Nat × Nat)), ∃ m, (k, m) ∈ insertOrMask k bit tbl
  | [] => ⟨bit, by simp [insertOrMask]⟩
  | (k', m') :: rest => by
      unfold insertOrMask
      split_ifs with hlt heq
      · exact ⟨bit, List.mem_cons_self⟩
      · rw [beq_iff_eq] at heq; subst heq
        exact ⟨m' ||| bit, List.mem_cons_self⟩
      · obtain ⟨m, hm⟩ := insertOrMask_mem_exists k bit rest
        exact ⟨m, List.mem_cons_of_mem _ hm⟩

private theorem insertOrMask_preserves_key {k bit w m0 : Nat} :
    ∀ {tbl : List (Nat × Nat)}, (w, m0) ∈ tbl → ∃ m, (w, m) ∈ insertOrMask k bit tbl
  | (k', m') :: rest, hm => by
      unfold insertOrMask
      rcases List.mem_cons.1 hm with heq | htl
      · rcases Prod.mk.inj heq with ⟨rfl, rfl⟩
        split_ifs with hlt heq
        · exact ⟨m0, List.mem_cons_of_mem _ List.mem_cons_self⟩
        · exact ⟨m0 ||| bit, List.mem_cons_self⟩
        · exact ⟨m0, List.mem_cons_self⟩
      · split_ifs with hlt heq
        · exact ⟨m0, List.mem_cons_of_mem _ (List.mem_cons_of_mem _ htl)⟩
        · exact ⟨m0, List.mem_cons_of_mem _ htl⟩
        · obtain ⟨m, hm'⟩ := insertOrMask_preserves_key htl
          exact ⟨m, List.mem_cons_of_mem _ hm'⟩

private theorem insertOrMask_testBit_iff {k b0 : Nat} :
    ∀ {tbl : List (Nat × Nat)},
      List.Pairwise (fun a b => a.1 < b.1) tbl →
      ∀ {w m b : Nat}, (w, m) ∈ insertOrMask k (1 <<< b0) tbl →
        (m.testBit b = true ↔ (w = k ∧ b = b0) ∨ ∃ m', (w, m') ∈ tbl ∧ m'.testBit b = true)
  | [], _, w, m, b, hm => by
      simp only [insertOrMask, List.mem_singleton, Prod.mk.injEq] at hm
      rcases hm with ⟨rfl, rfl⟩
      rw [testBit_one_shl]
      constructor
      · intro hb; exact Or.inl ⟨rfl, hb.symm⟩
      · rintro (⟨_, rfl⟩ | ⟨_, hnil, _⟩)
        · rfl
        · cases hnil
  | (k', m') :: rest, hpw, w, m, b, hm => by
      have hpw_cons := hpw
      rw [List.pairwise_cons] at hpw
      rcases hpw with ⟨hall, hrest⟩
      unfold insertOrMask at hm
      split_ifs at hm with hlt heq
      · simp only [List.mem_cons, Prod.mk.injEq] at hm
        rcases hm with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | htl
        · constructor
          · intro hb
            left; exact ⟨rfl, ((testBit_one_shl b0 b).1 hb).symm⟩
          · rintro (⟨_, rfl⟩ | ⟨m'', hm'', _⟩)
            · exact (testBit_one_shl _ _).2 rfl
            · exfalso
              rcases List.mem_cons.1 hm'' with he | hr
              · injection he with hk _; omega
              · have := hall (w, m'') hr; omega
        · have hwk : w ≠ k := by omega
          constructor
          · intro hb; right; exact ⟨m, List.mem_cons_self, hb⟩
          · rintro (⟨hw, _⟩ | ⟨m'', hm'', hb⟩)
            · exact absurd hw hwk
            · rw [pairwise_key_unique hpw_cons List.mem_cons_self hm'']; exact hb
        · have hwk : w ≠ k := by have := hall (w, m) htl; omega
          constructor
          · intro hb; right; exact ⟨m, List.mem_cons_of_mem _ htl, hb⟩
          · rintro (⟨hw, _⟩ | ⟨m'', hm'', hb⟩)
            · exact absurd hw hwk
            · rw [pairwise_key_unique hpw_cons (List.mem_cons_of_mem _ htl) hm'']; exact hb
      · rw [beq_iff_eq] at heq; subst heq
        simp only [List.mem_cons, Prod.mk.injEq] at hm
        rcases hm with ⟨rfl, rfl⟩ | htl
        · rw [Nat.testBit_or, Bool.or_eq_true, testBit_one_shl]
          constructor
          · rintro (hb | rfl)
            · right; exact ⟨m', List.mem_cons_self, hb⟩
            · left; exact ⟨rfl, rfl⟩
          · rintro (⟨_, rfl⟩ | ⟨m'', hm'', hb⟩)
            · right; rfl
            · left; rw [pairwise_key_unique hpw_cons List.mem_cons_self hm'']; exact hb
        · have hwk : w ≠ k := by have := hall (w, m) htl; omega
          constructor
          · intro hb; right; exact ⟨m, List.mem_cons_of_mem _ htl, hb⟩
          · rintro (⟨hw, _⟩ | ⟨m'', hm'', hb⟩)
            · exact absurd hw hwk
            · rw [pairwise_key_unique hpw_cons (List.mem_cons_of_mem _ htl) hm'']; exact hb
      · rw [beq_iff_eq] at heq
        simp only [List.mem_cons, Prod.mk.injEq] at hm
        rcases hm with ⟨rfl, rfl⟩ | hrec
        · have hwk : w ≠ k := fun h => heq h.symm
          constructor
          · intro hb; right; exact ⟨m, List.mem_cons_self, hb⟩
          · rintro (⟨hw, _⟩ | ⟨m'', hm'', hb⟩)
            · exact absurd hw hwk
            · rw [pairwise_key_unique hpw_cons List.mem_cons_self hm'']; exact hb
        · rw [insertOrMask_testBit_iff hrest hrec]
          have hwk' : w ≠ k' := by
            rcases insertOrMask_key_mem hrec with rfl | ⟨m'', hm''⟩
            · exact heq
            · have := hall (w, m'') hm''; omega
          constructor
          · rintro (h1 | ⟨m'', hm'', hb⟩)
            · left; exact h1
            · right; exact ⟨m'', List.mem_cons_of_mem _ hm'', hb⟩
          · rintro (h1 | ⟨m'', hm'', hb⟩)
            · left; exact h1
            · right
              rcases List.mem_cons.1 hm'' with he | hr
              · injection he with hk _; exact absurd hk hwk'
              · exact ⟨m'', hr, hb⟩

private def FoldInv (seen : List (Nat × Nat)) (tbl : List (Nat × Nat)) : Prop :=
  List.Pairwise (fun a b => a.1 < b.1) tbl ∧
  (∀ w m b, (w, m) ∈ tbl → (m.testBit b = true ↔ (w, b) ∈ seen)) ∧
  (∀ w b, (w, b) ∈ seen → ∃ m, (w, m) ∈ tbl)

private theorem foldl_insertOrMask_inv :
    ∀ (rem seen : List (Nat × Nat)) (tbl : List (Nat × Nat)),
      FoldInv seen tbl →
      FoldInv (seen ++ rem) (rem.foldl (fun t (k, b) => insertOrMask k (1 <<< b) t) tbl)
  | [], seen, tbl, hInv => by simpa using hInv
  | (k, b0) :: rem, seen, tbl, ⟨hpw, hiff, hex⟩ => by
      have hInv' : FoldInv (seen ++ [(k, b0)]) (insertOrMask k (1 <<< b0) tbl) := by
        refine ⟨insertOrMask_pairwise k (1 <<< b0) hpw, ?_, ?_⟩
        · intro w m b hm
          rw [insertOrMask_testBit_iff hpw hm, List.mem_append, List.mem_singleton, Prod.mk.injEq]
          constructor
          · rintro (hkb | ⟨m', hm', hb⟩)
            · right; exact hkb
            · left; exact (hiff w m' b hm').1 hb
          · rintro (hseen | hkb)
            · obtain ⟨m', hm'⟩ := hex w b hseen
              right; exact ⟨m', hm', (hiff w m' b hm').2 hseen⟩
            · left; exact hkb
        · intro w b hmem
          rw [List.mem_append, List.mem_singleton, Prod.mk.injEq] at hmem
          rcases hmem with hseen | ⟨rfl, rfl⟩
          · obtain ⟨m0, hm0⟩ := hex w b hseen
            exact insertOrMask_preserves_key hm0
          · exact insertOrMask_mem_exists _ _ tbl
      have hrec := foldl_insertOrMask_inv rem (seen ++ [(k, b0)]) (insertOrMask k (1 <<< b0) tbl) hInv'
      simpa [List.append_assoc] using hrec

private theorem foldMaskTbl_spec (items : List (Nat × Nat)) :
    FoldInv items (foldMaskTbl items) := by
  have h0 : FoldInv [] [] :=
    ⟨List.Pairwise.nil, fun _ _ _ h => False.elim (List.not_mem_nil h),
     fun _ _ h => False.elim (List.not_mem_nil h)⟩
  simpa [foldMaskTbl] using foldl_insertOrMask_inv items [] [] h0

private theorem bsearchAux_of_sorted {α : Type} (arr : Array (Nat × α))
    (hsort : ∀ i j (hi : i < arr.size) (hj : j < arr.size), i < j → (arr[i]).1 < (arr[j]).1)
    {idx : Nat} (hidx : idx < arr.size) :
    ∀ fuel lo hi, lo ≤ idx → idx < hi → hi ≤ arr.size → hi - lo ≤ fuel →
      FastTangleExec.bsearchAux arr (arr[idx]).1 fuel lo hi = some (⟨idx, hidx⟩, (arr[idx]).2)
  | 0, lo, hi, hlo, hhi, _, hfuel => by omega
  | fuel + 1, lo, hi, hlo, hhi, hsz, hfuel => by
      have hlt : lo < hi := by omega
      have hmid : (lo + hi) / 2 < arr.size := by omega
      unfold FastTangleExec.bsearchAux
      rw [dite_eq_left hlt, dite_eq_left hmid]
      dsimp only
      rcases Nat.lt_trichotomy ((lo + hi) / 2) idx with h1 | h2 | h3
      · have hklt : (arr[(lo + hi) / 2]).1 < (arr[idx]).1 := hsort _ _ hmid hidx h1
        have hneq : ((arr[(lo + hi) / 2]).1 == (arr[idx]).1) = false :=
          beq_false_of_ne (Nat.ne_of_lt hklt)
        rw [hneq]; simp only [Bool.false_eq_true, ↓reduceIte, hklt]
        exact bsearchAux_of_sorted arr hsort hidx fuel ((lo + hi) / 2 + 1) hi
          (by omega) hhi hsz (by omega)
      · subst h2
        simp
      · have hkgt : (arr[idx]).1 < (arr[(lo + hi) / 2]).1 := hsort _ _ hidx hmid h3
        have hneq : ((arr[(lo + hi) / 2]).1 == (arr[idx]).1) = false :=
          beq_false_of_ne (Nat.ne_of_gt hkgt)
        have hnlt : ¬ ((arr[(lo + hi) / 2]).1 < (arr[idx]).1) := by omega
        rw [hneq]; simp only [Bool.false_eq_true, ↓reduceIte, hnlt]
        exact bsearchAux_of_sorted arr hsort hidx fuel lo ((lo + hi) / 2)
          hlo h3 (by omega) (by omega)

private theorem list_pairwise_getElem {α : Type} {L : List α} {R : α → α → Prop}
    (hpw : List.Pairwise R L) :
    ∀ i j (hi : i < L.length) (hj : j < L.length), i < j → R L[i] L[j] := by
  induction L with
  | nil => intro i _ hi; simp at hi
  | cons hd tl ih =>
      rw [List.pairwise_cons] at hpw
      intro i j hi hj hij
      cases i with
      | zero =>
          cases j with
          | zero => omega
          | succ j' =>
              have hj' : j' < tl.length := by simp at hj; omega
              exact hpw.1 tl[j'] (List.getElem_mem hj')
      | succ i' =>
          cases j with
          | zero => omega
          | succ j' =>
              exact ih hpw.2 i' j' (by simp at hi; omega) (by simp at hj; omega) (by omega)

private theorem bsearch_map_toArray {α : Type} {L : List (Nat × Nat)}
    (hpw : List.Pairwise (fun a b => a.1 < b.1) L)
    (f : Nat × Nat → Nat × α) (hf1 : ∀ p, (f p).1 = p.1)
    {w m : Nat} (hmem : (w, m) ∈ L) :
    ∃ idx, FastTangleExec.bsearch (L.map f).toArray w = some (idx, (f (w, m)).2) := by
  obtain ⟨idx, hidx_L, hget⟩ := List.mem_iff_getElem.1 hmem
  let arr := (L.map f).toArray
  have harr_sz : arr.size = L.length := by simp [arr]
  have hidx : idx < arr.size := by omega
  have hsort : ∀ i j (hi : i < arr.size) (hj : j < arr.size), i < j → (arr[i]).1 < (arr[j]).1 := by
    intro i j hi hj hij
    have hiL : i < L.length := by omega
    have hjL : j < L.length := by omega
    have hgi : arr[i] = f L[i] := by simp [arr]
    have hgj : arr[j] = f L[j] := by simp [arr]
    rw [hgi, hgj, hf1, hf1]
    exact list_pairwise_getElem hpw i j hiL hjL hij
  have harr_idx : arr[idx] = f (w, m) := by simp [arr, hget]
  have hk_eq : (arr[idx]).1 = w := by rw [harr_idx, hf1]
  refine ⟨⟨idx, hidx⟩, ?_⟩
  unfold FastTangleExec.bsearch
  have hb := bsearchAux_of_sorted arr hsort hidx (arr.size + 1) 0 arr.size
    (Nat.zero_le _) hidx (Nat.le_refl _) (by omega)
  rw [hk_eq, harr_idx] at hb
  exact hb

/-! ## 2. Canonical Arc Invariants (`allCanonArcs` -> `isCanonArc` & `code_col`) -/

private def CanonLoopInv (used m0 m1 m2 m3 nxt : Nat) : Prop :=
  used ≤ 4 ∧ nxt = used ∧
  m0 = (if 0 < used then 0 else 4) ∧
  m1 = (if 1 < used then 1 else 4) ∧
  m2 = (if 2 < used then 2 else 4) ∧
  m3 = (if 3 < used then 3 else 4)

private theorem allCanonArcsAux_props :
    ∀ fuel pos used acc m0 m1 m2 m3 nxt,
      CanonLoopInv used m0 m1 m2 m3 nxt →
      (∀ j, 2 * pos ≤ j → acc.testBit j = false) →
      ∀ wCan ∈ FastTangleExec.allCanonArcsAux fuel pos used acc,
        FastTangleExec.canonLoop wCan fuel pos m0 m1 m2 m3 nxt acc = wCan ∧
        (∀ t, t < pos → FastTangleExec.col wCan t = FastTangleExec.col acc t)
  | 0, pos, _, acc, _, _, _, _, _, _, _, wCan, hmem => by
      simp only [FastTangleExec.allCanonArcsAux, List.mem_singleton] at hmem
      subst hmem
      exact ⟨rfl, fun _ _ => rfl⟩
  | fuel + 1, pos, used, acc, m0, m1, m2, m3, nxt, hInv, hhigh, wCan, hmem => by
      unfold FastTangleExec.allCanonArcsAux at hmem
      rw [List.mem_flatMap] at hmem
      obtain ⟨d, hd_range, hmem'⟩ := hmem
      rw [List.mem_range] at hd_range
      have hd4 : d < 4 := by omega
      let acc' := acc ||| FastTangleExec.shlFast d (2 * pos)
      have hacc'_eq : acc' = acc ||| (d <<< (2 * pos)) := by
        simp [acc', FastTangleBridge.shlFast_eq]
      have hhigh' : ∀ j, 2 * (pos + 1) ≤ j → acc'.testBit j = false := by
        rw [hacc'_eq]
        exact DCheck.S1.or_high acc d pos hd4 hhigh
      have hcol_acc'_low : ∀ t, t < pos → FastTangleExec.col acc' t = FastTangleExec.col acc t := by
        intro t ht
        rw [hacc'_eq, ← FastTangleBridge.col_eq, ← FastTangleBridge.col_eq]
        exact DCheck.S1.col_or_low acc d pos t ht
      have hcol_acc'_pos : FastTangleExec.col acc' pos = d := by
        rw [hacc'_eq, ← FastTangleBridge.col_eq]
        exact DCheck.S1.col_or_top acc d pos hd4 hhigh
      rcases hInv with ⟨hused4, hnxt, hm0, hm1, hm2, hm3⟩
      subst nxt; subst m0; subst m1; subst m2; subst m3
      by_cases hdu : d = used
      · subst used
        let m0' := if d == 0 then d else (if 0 < d then 0 else 4)
        let m1' := if d == 1 then d else (if 1 < d then 1 else 4)
        let m2' := if d == 2 then d else (if 2 < d then 2 else 4)
        let m3' := if d == 3 then d else (if 3 < d then 3 else 4)
        have hInv' : CanonLoopInv (d + 1) m0' m1' m2' m3' (d + 1) := by
          unfold CanonLoopInv
          rcases (show d = 0 ∨ d = 1 ∨ d = 2 ∨ d = 3 by omega) with rfl | rfl | rfl | rfl <;>
            decide
        have hbeq_t : (d == d) = true := beq_self_eq_true d
        rw [hbeq_t, ite_eq_left rfl] at hmem'
        obtain ⟨hcan_rec, hcol_rec⟩ :=
          allCanonArcsAux_props fuel (pos + 1) (d + 1) acc' m0' m1' m2' m3' (d + 1) hInv' hhigh' wCan hmem'
        have hc_pos : FastTangleExec.col wCan pos = d := by
          rw [hcol_rec pos (by omega), hcol_acc'_pos]
        refine ⟨?_, fun t ht => (hcol_rec t (by omega)).trans (hcol_acc'_low t ht)⟩
        unfold FastTangleExec.canonLoop
        rw [hc_pos]
        rcases (show d = 0 ∨ d = 1 ∨ d = 2 ∨ d = 3 by omega) with rfl | rfl | rfl | rfl <;>
          simpa [m0', m1', m2', m3', acc'] using hcan_rec
      · have hd_lt_used : d < used := by omega
        have hbeq_f : (d == used) = false := beq_false_of_ne hdu
        rw [hbeq_f] at hmem'
        simp only [Bool.false_eq_true, ↓reduceIte] at hmem'
        have hInv' : CanonLoopInv used
            (if 0 < used then 0 else 4) (if 1 < used then 1 else 4)
            (if 2 < used then 2 else 4) (if 3 < used then 3 else 4) used :=
          ⟨hused4, rfl, rfl, rfl, rfl, rfl⟩
        obtain ⟨hcan_rec, hcol_rec⟩ :=
          allCanonArcsAux_props fuel (pos + 1) used acc' _ _ _ _ _ hInv' hhigh' wCan hmem'
        have hc_pos : FastTangleExec.col wCan pos = d := by
          rw [hcol_rec pos (by omega), hcol_acc'_pos]
        refine ⟨?_, fun t ht => (hcol_rec t (by omega)).trans (hcol_acc'_low t ht)⟩
        unfold FastTangleExec.canonLoop
        rw [hc_pos]
        rcases (show d = 0 ∨ d = 1 ∨ d = 2 ∨ d = 3 by omega) with rfl | rfl | rfl | rfl <;>
          rcases (show used = 1 ∨ used = 2 ∨ used = 3 ∨ used = 4 by omega) with rfl | rfl | rfl | rfl <;>
          (try omega) <;>
          simpa [acc'] using hcan_rec

private theorem allCanonArcsAux_high_zero :
    ∀ fuel pos used acc,
      (∀ j, 2 * pos ≤ j → acc.testBit j = false) →
      ∀ wCan ∈ FastTangleExec.allCanonArcsAux fuel pos used acc,
        ∀ j, 2 * (pos + fuel) ≤ j → wCan.testBit j = false
  | 0, pos, _, acc, hhigh, wCan, hmem, j, hj => by
      simp only [FastTangleExec.allCanonArcsAux, List.mem_singleton] at hmem
      subst hmem; exact hhigh j (by omega)
  | fuel + 1, pos, used, acc, hhigh, wCan, hmem, j, hj => by
      unfold FastTangleExec.allCanonArcsAux at hmem
      rw [List.mem_flatMap] at hmem
      obtain ⟨d, hd_range, hmem'⟩ := hmem
      rw [List.mem_range] at hd_range
      have hhigh' : ∀ j', 2 * (pos + 1) ≤ j' →
          (acc ||| FastTangleExec.shlFast d (2 * pos)).testBit j' = false := by
        rw [FastTangleBridge.shlFast_eq]
        exact DCheck.S1.or_high acc d pos (by omega) hhigh
      exact allCanonArcsAux_high_zero fuel (pos + 1) _ _ hhigh' wCan hmem' j (by omega)

private theorem code_col_eq_of_high_zero (w : Nat) :
    ∀ n, (∀ j, 2 * n ≤ j → w.testBit j = false) →
      FastTangleExec.code (fun s => FastTangleExec.col w s) n = w := by
  intro n hhigh
  apply Nat.eq_of_testBit_eq
  intro j
  by_cases hj : j < 2 * n
  · have hs_lt : j / 2 < n := by omega
    have hcode_col : FastTangleExec.col (FastTangleExec.code (fun s => FastTangleExec.col w s) n) (j / 2) =
        FastTangleExec.col w (j / 2) := by
      rw [← FastTangleBridge.code_eq, ← FastTangleBridge.col_eq]
      exact DCheck.R2.col_code (fun s => FastTangleExec.col w s)
        (fun s => by rw [← FastTangleBridge.col_eq]; exact DCheck.S1.col_lt w s) n (j / 2) hs_lt
    -- Relate `testBit j` to bit `j % 2` of `(x >>> (2 * (j / 2))) % 4`
    have hbit : ∀ x : Nat, x.testBit j = ((FastTangleExec.col x (j / 2)).testBit (j % 2)) := by
      intro x
      unfold FastTangleExec.col
      rw [show (4 : Nat) = 2 ^ 2 from rfl, Nat.testBit_mod_two_pow]
      have hlt2 : j % 2 < 2 := Nat.mod_lt _ (by decide)
      simp only [hlt2, decide_true, Bool.true_and, Nat.testBit_shiftRight]
      congr 1; omega
    rw [hbit, hcode_col, ← hbit]
  · have hge : 2 * n ≤ j := by omega
    have hr : w.testBit j = false := hhigh j hge
    have hl : (FastTangleExec.code (fun s => FastTangleExec.col w s) n).testBit j = false := by
      clear hr hhigh hj
      induction n generalizing j with
      | zero => exact Nat.zero_testBit j
      | succ m ih =>
          unfold FastTangleExec.code
          rw [FastTangleBridge.shlFast_eq, Nat.testBit_or]
          have h1 : (FastTangleExec.code (fun s => FastTangleExec.col w s) m).testBit j = false :=
            ih j (by omega)
          have h2 : ((FastTangleExec.col w m) <<< (2 * m)).testBit j = false := by
            have hclt : FastTangleExec.col w m < 4 := by
              rw [← FastTangleBridge.col_eq]; exact DCheck.S1.col_lt w m
            simpa [Nat.zero_or] using DCheck.S1.or_high 0 (FastTangleExec.col w m) m hclt
              (fun k _ => Nat.zero_testBit k) j (by omega)
          rw [h1, h2]; rfl
    rw [hl, hr]

private theorem mem_allCanonArcs_spec {n wCan : Nat} (hm : wCan ∈ FastTangleExec.allCanonArcs n) :
    isCanonArc n wCan = true ∧ FastTangleExec.code (fun s => FastTangleExec.col wCan s) n = wCan := by
  have hInv0 : CanonLoopInv 0 4 4 4 4 0 := ⟨by decide, rfl, rfl, rfl, rfl, rfl⟩
  have hz0 : ∀ j, 2 * 0 ≤ j → (0 : Nat).testBit j = false := fun j _ => Nat.zero_testBit j
  obtain ⟨hcan, _⟩ := allCanonArcsAux_props n 0 0 0 4 4 4 4 0 hInv0 hz0 wCan hm
  have hhigh := allCanonArcsAux_high_zero n 0 0 0 hz0 wCan hm
  refine ⟨?_, code_col_eq_of_high_zero wCan n (fun j hj => hhigh j (by omega))⟩
  unfold isCanonArc FastTangleExec.canon
  exact beq_iff_eq.2 hcan

/-! ## 3. Live Frontier Variables, `S₄` Permutation Inverses, & `traceProg` Equivalence -/

private theorem extendVar_isSome {x y : Nat} {st st' : FrontierState}
    (hm : st' ∈ extendVar x st) (hy : y = x ∨ (lookupCol st y).isSome = true) :
    (lookupCol st' y).isSome = true := by
  unfold extendVar at hm
  cases hLook : lookupCol st x with
  | some c0 =>
      rw [hLook, List.mem_singleton] at hm; subst hm
      rcases hy with rfl | hsome
      · simp [hLook]
      · exact hsome
  | none =>
      rw [hLook, List.mem_map] at hm
      obtain ⟨c, _, rfl⟩ := hm
      unfold lookupCol
      by_cases hxy : x == y
      · simp [hxy]
      · simp only [hxy, Bool.false_eq_true, ↓reduceIte]
        rcases hy with rfl | hsome
        · simp at hxy
        · exact hsome

private theorem lookupCol_eraseVar (h y : Nat) (hne : y ≠ h) :
    ∀ (st : FrontierState), lookupCol (eraseVar h st) y = lookupCol st y
  | [] => rfl
  | (x, c) :: rest => by
      rw [eraseVar, List.filter_cons]
      by_cases hxh : (x != h) = true
      · rw [ite_eq_left hxh]
        change (if (x == y) = true then some c else lookupCol (eraseVar h rest) y) =
          (if (x == y) = true then some c else lookupCol rest y)
        rw [lookupCol_eraseVar h y hne rest]
      · rw [ite_eq_right hxh]
        simp only [Bool.not_eq_true, bne_eq_false_iff_eq] at hxh
        subst hxh
        have hxy : (x == y) = false := beq_false_of_ne hne.symm
        change lookupCol (eraseVar x rest) y =
          (if (x == y) = true then some c else lookupCol rest y)
        rw [hxy, ite_eq_right (by decide)]
        exact lookupCol_eraseVar x y hne rest

private theorem lookupCol_isSome_of_mem_liveVars :
    ∀ (p : K3Prog) {st : FrontierState} {v : Nat},
      st ∈ evalK3ProgCanon p → v ∈ liveVars p → (lookupCol st v).isSome = true
  | .seedK3 u w z, st, v, hst, hv => by
      unfold evalK3ProgCanon at hst
      split at hst
      · rw [List.mem_singleton] at hst; subst hst
        simp only [liveVars, List.mem_cons, List.not_mem_nil, or_false] at hv
        rcases hv with rfl | rfl | rfl
        · by_cases h1 : (z == v) = true
          · simp [lookupCol, h1]
          · by_cases h2 : (w == v) = true <;> simp [lookupCol, h1, h2]
        · by_cases h1 : (z == v) = true <;> simp [lookupCol, h1]
        · simp [lookupCol]
      · simp at hst
  | .glueK3 q a b w, st, v, hst, hv => by
      simp only [evalK3ProgCanon, evalGlueStep, List.mem_flatMap, List.mem_filter] at hst
      obtain ⟨st0, h0, st1, h1, st2, h2, h3, _⟩ := hst
      simp only [liveVars, List.mem_cons] at hv
      rcases hv with rfl | rfl | rfl | hq
      · exact extendVar_isSome h3 (Or.inr (extendVar_isSome h2 (Or.inr (extendVar_isSome h1 (Or.inl rfl)))))
      · exact extendVar_isSome h3 (Or.inr (extendVar_isSome h2 (Or.inl rfl)))
      · exact extendVar_isSome h3 (Or.inl rfl)
      · exact extendVar_isSome h3 (Or.inr (extendVar_isSome h2 (Or.inr (extendVar_isSome h1
          (Or.inr (lookupCol_isSome_of_mem_liveVars q h0 hq))))))
  | .forgetVertex q h, st, v, hst, hv => by
      simp only [evalK3ProgCanon, evalForgetStep, mem_dedupList, List.mem_map] at hst
      obtain ⟨st0, h0, rfl⟩ := hst
      simp only [liveVars, List.mem_filter, bne_iff_ne] at hv
      rw [lookupCol_eraseVar h v hv.2 st0]
      exact lookupCol_isSome_of_mem_liveVars q h0 hv.1

private def invTuple (σ : Color4 × Color4 × Color4 × Color4) : Color4 × Color4 × Color4 × Color4 :=
  (invPermTuple σ 0, invPermTuple σ 1, invPermTuple σ 2, invPermTuple σ 3)

private theorem invTuple_props_check :
    (allPerms4.all fun σ =>
      allPerms4.contains (invTuple σ) &&
      (SingleRuleK3.fin4List.all fun x => applyPermTuple (invTuple σ) (applyPermTuple σ x) == x) &&
      (SingleRuleK3.fin4List.all fun x => applyPermTuple σ (applyPermTuple (invTuple σ) x) == x)) = true := by
  decide

private theorem invTuple_mem {σ} (hσ : σ ∈ allPerms4) : invTuple σ ∈ allPerms4 := by
  have h := List.all_eq_true.1 invTuple_props_check σ hσ
  exact List.contains_iff_mem.1 (bool_and_left (bool_and_left h))

private theorem applyPermTuple_invTuple_left {σ} (hσ : σ ∈ allPerms4) (x : Color4) :
    applyPermTuple (invTuple σ) (applyPermTuple σ x) = x := by
  have h := bool_and_right (bool_and_left (List.all_eq_true.1 invTuple_props_check σ hσ))
  exact beq_iff_eq.1 (List.all_eq_true.1 h x (mem_fin4List x))

private theorem applyPermTuple_invTuple_right {σ} (hσ : σ ∈ allPerms4) (x : Color4) :
    applyPermTuple σ (applyPermTuple (invTuple σ) x) = x := by
  have h := bool_and_right (List.all_eq_true.1 invTuple_props_check σ hσ)
  exact beq_iff_eq.1 (List.all_eq_true.1 h x (mem_fin4List x))

/-- Soundness & completeness of `(evalK3ProgCanonFast p) × allPerms4` frontier evaluation on live ports: -/
private theorem frontier_eval_iff_validProgColoring (p : K3Prog) :
    (∀ st ∈ evalK3ProgCanonFast p, ∀ σ ∈ allPerms4,
      ValidProgColoring p (fun v => applyPermTuple σ ((lookupCol st v).getD 0))) ∧
    (∀ col : Nat → Color4, ValidProgColoring p col →
      ∃ st ∈ evalK3ProgCanonFast p, ∃ σ ∈ allPerms4,
        ∀ v ∈ liveVars p, applyPermTuple σ ((lookupCol st v).getD 0) = col v) := by
  refine ⟨?_, ?_⟩
  · intro st hst σ hσ
    rw [← evalK3ProgCanonFast_iff_validColoring]
    refine ⟨invTuple σ, invTuple_mem hσ, st, hst, ?_⟩
    have hFunc := evalK3ProgCanon_functional p st ((mem_evalK3ProgCanonFast p st).1 hst)
    intro x cx hx
    have hLook := lookupCol_some_of_mem_functional hFunc hx
    simp only [Function.comp_apply, hLook, Option.getD_some, applyPermTuple_invTuple_left hσ]
  · intro col hVal
    obtain ⟨τ, hτ, st, hst, hCons⟩ := (evalK3ProgCanonFast_iff_validColoring p col).2 hVal
    refine ⟨st, hst, invTuple τ, invTuple_mem hτ, ?_⟩
    intro v hv
    have hst_can := (mem_evalK3ProgCanonFast p st).1 hst
    have hsome := lookupCol_isSome_of_mem_liveVars p hst_can hv
    obtain ⟨cv, hLook⟩ := Option.isSome_iff_exists.1 hsome
    have hcv := lookupCol_eq_of_consistent hCons hLook
    simp only [hLook, Option.getD_some, hcv, Function.comp_apply, applyPermTuple_invTuple_left hτ]

private def ExistForg : List Nat → (Nat → Color4) → ((Nat → Color4) → Prop) → Prop
  | [], col, P => P col
  | h :: hs, col, P => ∃ ch : Color4, ExistForg hs (updateCol col h ch) P

private def EdgesProper (edges : List (Nat × Nat)) (col : Nat → Color4) : Prop :=
  ∀ e ∈ edges, col e.1 ≠ col e.2

private theorem updateCol_self (col : Nat → Color4) (h : Nat) :
    updateCol col h (col h) = col := by
  funext x
  by_cases hx : x = h
  · subst hx; exact updateCol_same col x (col x)
  · exact updateCol_ne col (col h) hx

private theorem existForg_of_self (forg : List Nat) (col : Nat → Color4)
    {P : (Nat → Color4) → Prop} (hP : P col) : ExistForg forg col P := by
  induction forg with
  | nil => exact hP
  | cons h hs ih => exact ⟨col h, by rw [updateCol_self]; exact ih⟩

private theorem existForg_elim :
    ∀ (forg : List Nat) (col : Nat → Color4) {P : (Nat → Color4) → Prop},
      ExistForg forg col P →
      ∃ colFull : Nat → Color4, (∀ v, forg.contains v = false → colFull v = col v) ∧ P colFull
  | [], col, _, hP => ⟨col, fun _ _ => rfl, hP⟩
  | h :: hs, col, P, ⟨ch, hrec⟩ => by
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
  | [], col1, col2, P, Q, hcol, hPQ => hPQ col1 col2 hcol
  | h :: hs, col1, col2, P, Q, hcol, hPQ => by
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
  | [], col, _, _, _ => Iff.rfl
  | h :: hs, col, Q, R, hind => by
      simp only [ExistForg]
      constructor
      · rintro ⟨⟨ch, hQ⟩, hR⟩
        have hR' : R (updateCol col h ch) := (hind h List.mem_cons_self col ch).2 hR
        exact ⟨ch, (existForg_and_right hs (updateCol col h ch)
          (fun x hx => hind x (List.mem_cons_of_mem _ hx))).1 ⟨hQ, hR'⟩⟩
      · rintro ⟨ch, hQR⟩
        obtain ⟨hQ, hR'⟩ := (existForg_and_right hs (updateCol col h ch)
          (fun x hx => hind x (List.mem_cons_of_mem _ hx))).2 hQR
        exact ⟨⟨ch, hQ⟩, (hind h List.mem_cons_self col ch).1 hR'⟩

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

private theorem traceProg_iff :
    ∀ (p : K3Prog) {forg : List Nat} {edges : List (Nat × Nat)},
      traceProg p = some (forg, edges) →
      (∀ h ∈ forg, h < 1000) ∧
      (∀ e ∈ edges, e.1 < 1000 ∧ e.2 < 1000) ∧
      (∀ col : Nat → Color4, ValidProgColoring p col ↔ ExistForg forg col (EdgesProper edges))
  | .seedK3 u v w, forg, edges, htr => by
      unfold traceProg at htr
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
      unfold traceProg at htr
      split_ifs at htr with hc
      cases hq : traceProg q with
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
          obtain ⟨hf1000, he1000, ih⟩ := traceProg_iff q hq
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
      unfold traceProg at htr
      by_cases h1000 : Nat.ble 1000 h = true
      · rw [ite_eq_left h1000] at htr
        have hh_ge : 1000 ≤ h := ble_iff.1 h1000
        cases pInner with
        | seedK3 _ _ _ => simp at htr
        | forgetVertex _ _ => simp at htr
        | glueK3 pMid x z2 w =>
          cases pMid with
          | seedK3 _ _ _ => simp at htr
          | forgetVertex _ _ => simp at htr
          | glueK3 q a b z1 =>
            dsimp only at htr
            split_ifs at htr with hg
            cases hq : traceProg q with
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
              obtain ⟨hf1000, he1000, ih⟩ := traceProg_iff q hq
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
                  · intro v hv
                    exact updateCol_ne col cz (by omega)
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
        cases hq : traceProg pInner with
        | none => simp [hq] at htr
        | some fe =>
            rcases fe with ⟨forg0, edges0⟩
            rw [hq] at htr
            dsimp only at htr
            split_ifs at htr with hnf
            simp only [Option.some.injEq, Prod.mk.injEq] at htr
            rcases htr with ⟨rfl, rfl⟩
            obtain ⟨hf1000, he1000, ih⟩ := traceProg_iff pInner hq
            refine ⟨?_, he1000, ?_⟩
            · intro y hy
              rcases List.mem_cons.1 hy with rfl | hy0
              · exact hh_lt
              · exact hf1000 y hy0
            · intro col
              simp only [ValidProgColoring, ExistForg]
              exact exists_congr fun ch => ih (updateCol col h ch)

/-! ## 4. Atom-Level Soundness & Completeness (`checkCapProgCover` -> `checkCapAtomValid`) -/

private theorem fin4All_iff (pred : FastTangleExec.Col4 → Bool) :
    FastTangleExec.Perm4.fin4All pred = true ↔ ∀ c : FastTangleExec.Col4, pred c = true := by
  unfold FastTangleExec.Perm4.fin4All
  simp only [Bool.and_eq_true]
  constructor
  · rintro ⟨⟨⟨h0, h1⟩, h2⟩, h3⟩ ⟨v, hv⟩
    rcases (show v = 0 ∨ v = 1 ∨ v = 2 ∨ v = 3 by omega) with rfl | rfl | rfl | rfl <;> assumption
  · intro h; exact ⟨⟨⟨h 0, h 1⟩, h 2⟩, h 3⟩

private theorem nodupNat_iff : ∀ (xs : List Nat), nodupNat xs = true ↔ xs.Nodup
  | [] => by simp [nodupNat]
  | x :: xs => by
      simp only [nodupNat, Bool.and_eq_true, Bool.not_eq_true', contains_false_iff,
        List.nodup_cons, nodupNat_iff xs]

private theorem hasUndirEdge_sound {edges : List (Nat × Nat)} {col : Nat → Color4}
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

private theorem list_getD_eq_getElem {α : Type} (xs : List α) (i : Nat) (d : α) (hi : i < xs.length) :
    xs.getD i d = xs[i] := by
  rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hi, Option.getD_some]

private theorem list_find_some {α : Type} {p : α → Bool} :
    ∀ {xs : List α} {a : α}, xs.find? p = some a → p a = true
  | [], _, h => by simp at h
  | x :: xs, a, h => by
      unfold List.find? at h
      cases hp : p x
      · rw [hp] at h; exact list_find_some h
      · rw [hp, Option.some.injEq] at h; subst h; exact hp

private theorem cap_prog_iff_hasExt {C : CapAtomSpec} {pts : List Nat} {p : K3Prog}
    (hCov : checkCapProgCover C pts p = true)
    {arcCode : Nat} (hPropArc : isProperOpenArc C.nRing arcCode = true)
    (cu cv : FastTangleExec.Col4) :
    ((∃ col : Nat → Color4, ValidProgColoring p col ∧
        col (pts.getD 0 0) = cu ∧ col (pts.getD 1 0) = cv ∧
        ∀ s < C.nRing, col (pts.getD (2 + s) 0) = FastTangleExec.colFin arcCode s) ↔
      FastTangleExec.capHasExt C [] [] arcCode cu cv = true) := by
  unfold checkCapProgCover at hCov
  cases htr : traceProg p with
  | none => simp [htr] at hCov
  | some fe =>
    rcases fe with ⟨forg, edges⟩
    rw [htr] at hCov
    dsimp only at hCov
    repeat rw [Bool.and_eq_true] at hCov
    repeat rw [and_assoc] at hCov
    rcases hCov with ⟨_, hm_ra, hm_ia, hpu, hpv, hadj_wf, hpts_len, hpt0, hpt1, _, hnd_bool, hring_ge,
      hforg_all, hfwd_atom, _, hconv⟩
    replace hm_ra := ble_iff.1 hm_ra
    replace hm_ia := ble_iff.1 hm_ia
    replace hpu := blt_iff.1 hpu
    replace hpv := blt_iff.1 hpv
    replace hpts_len := beq_iff_eq.1 hpts_len
    replace hpt0 := beq_iff_eq.1 hpt0
    replace hpt1 := beq_iff_eq.1 hpt1
    let ringAdjL := C.ringAdj.toList.map Array.toList
    let intAdjL := C.intAdj.toList.map Array.toList
    have hpt0' : pts.getD 0 0 = C.poleU := by
      rw [list_getD_eq_getElem pts 0 0 (by omega), ← list_getD_eq_getElem pts 0 9999 (by omega), hpt0]
    have hpt1' : pts.getD 1 0 = C.poleV := by
      rw [list_getD_eq_getElem pts 1 0 (by omega), ← list_getD_eq_getElem pts 1 9999 (by omega), hpt1]
    have hpt_ring : ∀ s < C.nRing, pts.getD (2 + s) 9999 = pts.getD (2 + s) 0 := by
      intro s hs
      rw [list_getD_eq_getElem pts (2 + s) 9999 (by omega), list_getD_eq_getElem pts (2 + s) 0 (by omega)]
    have hnd : (pts.drop 2).Nodup := (nodupNat_iff _).1 hnd_bool
    have hring_ge_m : ∀ s < C.nRing, C.mLocal ≤ pts.getD (2 + s) 0 := by
      intro s hs
      have hmem : pts[2 + s]'(by omega) ∈ pts.drop 2 := by
        have hdrop_get : (pts.drop 2)[s]'(by simp; omega) = pts[2 + s]'(by omega) := by simp
        rw [← hdrop_get]; exact List.getElem_mem _
      have hr := List.all_eq_true.1 hring_ge _ hmem
      simp only [Bool.and_eq_true, Nat.ble_eq] at hr
      rw [list_getD_eq_getElem pts (2 + s) 0 (by omega)]
      exact hr.1
    obtain ⟨_, _, htr_iff⟩ := traceProg_iff p htr
    rw [← FastTangleBridge.capHasExt_eq]
    constructor
    · -- Soundness: `ValidProgColoring p col` -> `capHasExt`
      rintro ⟨col, hVal, hcu, hcv, harc⟩
      rw [hpt0'] at hcu; rw [hpt1'] at hcv
      obtain ⟨colFull, hagree, hEdges⟩ := existForg_elim forg col ((htr_iff col).1 hVal)
      have hnot_forg_of_ge : ∀ v, C.mLocal ≤ v → forg.contains v = false := by
        intro v hv
        apply contains_false_iff.2
        intro hmem
        have hf := List.all_eq_true.1 hforg_all v hmem
        simp only [Bool.and_eq_true, Nat.blt_eq] at hf
        have := hf.1.1; omega
      have hpu_nf : forg.contains C.poleU = false := by
        apply contains_false_iff.2; intro hm
        have hf := List.all_eq_true.1 hforg_all _ hm
        simp only [Bool.and_eq_true, bne_iff_ne] at hf; exact hf.1.2 rfl
      have hpv_nf : forg.contains C.poleV = false := by
        apply contains_false_iff.2; intro hm
        have hf := List.all_eq_true.1 hforg_all _ hm
        simp only [Bool.and_eq_true, bne_iff_ne] at hf; exact hf.2 rfl
      have hcu' : colFull C.poleU = cu := (hagree C.poleU hpu_nf).trans hcu
      have hcv' : colFull C.poleV = cv := (hagree C.poleV hpv_nf).trans hcv
      have hCapVal : TangleEngine.CapValidCol C.toTE [] [] arcCode colFull := by
        refine ⟨?_, ?_⟩
        · intro a ha t ht
          dsimp only [FastTangleExec.CapAtomSpec.toTE] at ha ht
          have hfa := List.all_eq_true.1 hfwd_atom a (List.mem_range.2 ha)
          simp only [Bool.and_eq_true] at hfa
          have hra_sz : a < C.ringAdj.size := by simp at hm_ra; omega
          have hget_ra : ringAdjL.getD a [] = (C.ringAdj[a]'hra_sz).toList := by
            rw [list_getD_eq_getElem ringAdjL a [] (by simp [ringAdjL]; omega)]
            simp [ringAdjL]
          have ht_mem : t ∈ ringAdjL.getD a [] := by
            rw [hget_ra, Array.mem_toList_iff]
            rw [getElem!_pos _ a hra_sz] at ht
            exact ht
          have hed := List.all_eq_true.1 hfa.1 t ht_mem
          have hwf_a := List.all_eq_true.1 hadj_wf a (List.mem_range.2 ha)
          simp only [Bool.and_eq_true] at hwf_a
          have ht_lt : t < C.nRing := blt_iff.1 (List.all_eq_true.1 hwf_a.1 t ht_mem)
          rw [hpt_ring t ht_lt] at hed
          have hne := hasUndirEdge_sound hEdges hed
          have hrv_col : colFull (pts.getD (2 + t) 0) = TangleEngine.colFin arcCode t := by
            rw [hagree _ (hnot_forg_of_ge _ (hring_ge_m t ht_lt)), harc t ht_lt]
            rfl
          exact ⟨fun hc => by simp at hc, fun _ => by rw [← hrv_col]; exact hne.symm⟩
        · intro a ha b hb hba
          dsimp only [FastTangleExec.CapAtomSpec.toTE] at ha hb
          have hfa := List.all_eq_true.1 hfwd_atom a (List.mem_range.2 ha)
          simp only [Bool.and_eq_true] at hfa
          have hia_sz : a < C.intAdj.size := by simp at hm_ia; omega
          have hget_ia : intAdjL.getD a [] = (C.intAdj[a]'hia_sz).toList := by
            rw [list_getD_eq_getElem intAdjL a [] (by simp [intAdjL]; omega)]
            simp [intAdjL]
          have hb_mem : b ∈ intAdjL.getD a [] := by
            rw [hget_ia, Array.mem_toList_iff]
            rw [getElem!_pos _ a hia_sz] at hb
            exact hb
          have hed := List.all_eq_true.1 hfa.2 b hb_mem
          have hble_f : Nat.ble a b = false := by
            cases h : Nat.ble a b
            · rfl
            · exfalso; have := ble_iff.1 h; omega
          rw [hble_f, Bool.false_or] at hed
          have hne := hasUndirEdge_sound hEdges hed
          exact ⟨fun hc => by simp at hc, fun _ => hne⟩
      rw [← hcu', ← hcv']
      exact TangleEngine.capHasExt_complete C.toTE [] [] arcCode colFull hCapVal hpu hpv
    · -- Completeness: `capHasExt` + `isProperOpenArc` -> `ValidProgColoring p colFull`
      intro hExt
      obtain ⟨colsInt, hpu_eq, hpv_eq, hCapVal⟩ :=
        TangleEngine.capHasExt_sound C.toTE [] [] arcCode cu cv hpu hpv hExt
      dsimp only [FastTangleExec.CapAtomSpec.toTE] at hpu_eq hpv_eq
      let colFull : Nat → Color4 := fun v =>
        if v < C.mLocal then colsInt v
        else
          match (List.range C.nRing).find? (fun s => pts.getD (2 + s) 0 == v) with
          | some s => FastTangleExec.colFin arcCode s
          | none => 0
      have hcol_int : ∀ a < C.mLocal, colFull a = colsInt a := fun a ha => ite_eq_left ha
      have hcol_ring : ∀ s < C.nRing, colFull (pts.getD (2 + s) 0) = FastTangleExec.colFin arcCode s := by
        intro s hs
        have hge := hring_ge_m s hs
        have hnlt : ¬ (pts.getD (2 + s) 0 < C.mLocal) := by omega
        unfold colFull
        rw [ite_eq_right hnlt]
        cases hf : (List.range C.nRing).find? (fun s' => pts.getD (2 + s') 0 == pts.getD (2 + s) 0) with
        | none =>
            exfalso
            have := List.find?_eq_none.1 hf s (List.mem_range.2 hs)
            simp at this
        | some s' =>
            have hs'_mem := List.mem_of_find?_eq_some hf
            have hs'_b := list_find_some hf
            have hs'_eq : pts.getD (2 + s') 0 = pts.getD (2 + s) 0 := beq_iff_eq.1 hs'_b
            rw [List.mem_range] at hs'_mem
            have hdrop_inj : s' = s := by
              have h1 : (pts.drop 2)[s']'(by simp; omega) = pts.getD (2 + s') 0 := by
                rw [list_getD_eq_getElem pts (2 + s') 0 (by omega)]; simp
              have h2 : (pts.drop 2)[s]'(by simp; omega) = pts.getD (2 + s) 0 := by
                rw [list_getD_eq_getElem pts (2 + s) 0 (by omega)]; simp
              exact (List.Nodup.getElem_inj_iff hnd).1 (h1.trans (hs'_eq.trans h2.symm))
            rw [hdrop_inj]
      have hEdges : EdgesProper edges colFull := by
        intro ⟨x, y⟩ hmem
        have hal := List.all_eq_true.1 hconv (x, y) hmem
        unfold capAllowsEdge at hal
        simp only [Bool.or_eq_true, Bool.and_eq_true, Nat.blt_eq, List.any_eq_true,
          List.mem_range, beq_iff_eq] at hal
        rcases hal with (((⟨⟨hx_m, hy_m⟩, hxy_int⟩ | ⟨hx_m, t, ht_mem, hty⟩) | ⟨hy_m, t, ht_mem, htx⟩) |
            ⟨s, hs_lt, hxy_arc⟩)
        · rw [hcol_int x hx_m, hcol_int y hy_m]
          rcases hxy_int with ⟨hxy, hx_in_y⟩ | ⟨hyx, hy_in_x⟩
          · have hia_y : y < C.intAdj.size := by simp at hm_ia; omega
            have hx_arr : x ∈ C.toTE.intAdj[y]! := by
              have hget : intAdjL.getD y [] = (C.intAdj[y]'hia_y).toList := by
                rw [list_getD_eq_getElem intAdjL y [] (by simp [intAdjL]; omega)]; simp [intAdjL]
              have hmemL := List.contains_iff_mem.1 hx_in_y
              rw [hget, Array.mem_toList_iff] at hmemL
              dsimp only [FastTangleExec.CapAtomSpec.toTE]
              rwa [getElem!_pos _ y hia_y]
            exact (hCapVal.2 y hy_m x hx_arr hxy).2 rfl
          · have hia_x : x < C.intAdj.size := by simp at hm_ia; omega
            have hy_arr : y ∈ C.toTE.intAdj[x]! := by
              have hget : intAdjL.getD x [] = (C.intAdj[x]'hia_x).toList := by
                rw [list_getD_eq_getElem intAdjL x [] (by simp [intAdjL]; omega)]; simp [intAdjL]
              have hmemL := List.contains_iff_mem.1 hy_in_x
              rw [hget, Array.mem_toList_iff] at hmemL
              dsimp only [FastTangleExec.CapAtomSpec.toTE]
              rwa [getElem!_pos _ x hia_x]
            exact ((hCapVal.2 x hx_m y hy_arr hyx).2 rfl).symm
        · have hwf_x := List.all_eq_true.1 hadj_wf x (List.mem_range.2 hx_m)
          simp only [Bool.and_eq_true] at hwf_x
          have ht_lt : t < C.nRing := blt_iff.1 (List.all_eq_true.1 hwf_x.1 t ht_mem)
          rw [hpt_ring t ht_lt] at hty; subst hty
          rw [hcol_int x hx_m, hcol_ring t ht_lt]
          have hra_x : x < C.ringAdj.size := by simp at hm_ra; omega
          have ht_arr : t ∈ C.toTE.ringAdj[x]! := by
            have hget : ringAdjL.getD x [] = (C.ringAdj[x]'hra_x).toList := by
              rw [list_getD_eq_getElem ringAdjL x [] (by simp [ringAdjL]; omega)]; simp [ringAdjL]
            rw [hget, Array.mem_toList_iff] at ht_mem
            dsimp only [FastTangleExec.CapAtomSpec.toTE]
            rwa [getElem!_pos _ x hra_x]
          have hne := (hCapVal.1 x hx_m t ht_arr).2 rfl
          intro heq
          apply hne
          exact Fin.ext (congrArg Fin.val heq.symm)
        · have hwf_y := List.all_eq_true.1 hadj_wf y (List.mem_range.2 hy_m)
          simp only [Bool.and_eq_true] at hwf_y
          have ht_lt : t < C.nRing := blt_iff.1 (List.all_eq_true.1 hwf_y.1 t ht_mem)
          rw [hpt_ring t ht_lt] at htx; subst htx
          rw [hcol_int y hy_m, hcol_ring t ht_lt]
          have hra_y : y < C.ringAdj.size := by simp at hm_ra; omega
          have ht_arr : t ∈ C.toTE.ringAdj[y]! := by
            have hget : ringAdjL.getD y [] = (C.ringAdj[y]'hra_y).toList := by
              rw [list_getD_eq_getElem ringAdjL y [] (by simp [ringAdjL]; omega)]; simp [ringAdjL]
            rw [hget, Array.mem_toList_iff] at ht_mem
            dsimp only [FastTangleExec.CapAtomSpec.toTE]
            rwa [getElem!_pos _ y hra_y]
          have hne := (hCapVal.1 y hy_m t ht_arr).2 rfl
          intro heq
          apply hne
          exact Fin.ext (congrArg Fin.val heq)
        · have hs0 : s < C.nRing := by omega
          have hs1 : s + 1 < C.nRing := by omega
          have h2s1 : 2 + s + 1 = 2 + (s + 1) := by omega
          rw [h2s1, hpt_ring s hs0, hpt_ring (s + 1) hs1] at hxy_arc
          have hprop_s := List.all_eq_true.1 hPropArc s (List.mem_range.2 hs_lt)
          simp only [bne_iff_ne] at hprop_s
          rcases hxy_arc with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
          · rw [hcol_ring s hs0, hcol_ring (s + 1) hs1]
            intro heq; exact hprop_s (congrArg Fin.val heq)
          · rw [hcol_ring s hs0, hcol_ring (s + 1) hs1]
            intro heq; exact hprop_s (congrArg Fin.val heq.symm)
      refine ⟨colFull, (htr_iff colFull).2 (existForg_of_self forg colFull hEdges), ?_, ?_, hcol_ring⟩
      · rw [hpt0', hcol_int C.poleU hpu, hpu_eq]
      · rw [hpt1', hcol_int C.poleV hpv, hpv_eq]

private theorem bimod_prog_iff_hasExt {M : BimodAtomSpec} {pts : List Nat} {p : K3Prog}
    (hCov : checkBimodProgCover M pts p = true)
    {wCan : Nat} (hPropPair : isProperBimodPair M.nTop M.nBot wCan = true)
    (cu1 cv1 cu2 cv2 : FastTangleExec.Col4) :
    ((∃ col : Nat → Color4, ValidProgColoring p col ∧
        col (pts.getD 0 0) = cu1 ∧ col (pts.getD 1 0) = cv1 ∧
        col (pts.getD 2 0) = cu2 ∧ col (pts.getD 3 0) = cv2 ∧
        ∀ s < M.nTop + M.nBot, col (pts.getD (4 + s) 0) = FastTangleExec.colFin wCan s) ↔
      FastTangleExec.bimodHasExt M [] [] [] wCan
        (FastTangleExec.code (fun s => FastTangleExec.col wCan (M.nTop + s)) M.nBot)
        cu1 cv1 cu2 cv2 = true) := by
  let botCan := FastTangleExec.code (fun s => FastTangleExec.col wCan (M.nTop + s)) M.nBot
  change _ ↔ FastTangleExec.bimodHasExt M [] [] [] wCan botCan cu1 cv1 cu2 cv2 = true
  unfold checkBimodProgCover at hCov
  cases htr : traceProg p with
  | none => simp [htr] at hCov
  | some fe =>
    rcases fe with ⟨forg, edges⟩
    rw [htr] at hCov
    dsimp only at hCov
    repeat rw [Bool.and_eq_true] at hCov
    repeat rw [and_assoc] at hCov
    rcases hCov with ⟨_, hm_ta, hm_ba, hm_ia, hu1, hv1, hu2, hv2, hadj_wf, hpts_len,
      hpt0, hpt1, hpt2, hpt3, _, hnd_bool, hring_ge, hforg_all, hfwd_atom, _, _, hconv⟩
    replace hm_ta := ble_iff.1 hm_ta
    replace hm_ba := ble_iff.1 hm_ba
    replace hm_ia := ble_iff.1 hm_ia
    replace hu1 := blt_iff.1 hu1
    replace hv1 := blt_iff.1 hv1
    replace hu2 := blt_iff.1 hu2
    replace hv2 := blt_iff.1 hv2
    replace hpts_len := beq_iff_eq.1 hpts_len
    replace hpt0 := beq_iff_eq.1 hpt0
    replace hpt1 := beq_iff_eq.1 hpt1
    replace hpt2 := beq_iff_eq.1 hpt2
    replace hpt3 := beq_iff_eq.1 hpt3
    let topAdjL := M.topAdj.toList.map Array.toList
    let botAdjL := M.botAdj.toList.map Array.toList
    let intAdjL := M.intAdj.toList.map Array.toList
    have hpt0' : pts.getD 0 0 = M.lu1 := by
      rw [list_getD_eq_getElem pts 0 0 (by omega), ← list_getD_eq_getElem pts 0 9999 (by omega), hpt0]
    have hpt1' : pts.getD 1 0 = M.lv1 := by
      rw [list_getD_eq_getElem pts 1 0 (by omega), ← list_getD_eq_getElem pts 1 9999 (by omega), hpt1]
    have hpt2' : pts.getD 2 0 = M.lu2 := by
      rw [list_getD_eq_getElem pts 2 0 (by omega), ← list_getD_eq_getElem pts 2 9999 (by omega), hpt2]
    have hpt3' : pts.getD 3 0 = M.lv2 := by
      rw [list_getD_eq_getElem pts 3 0 (by omega), ← list_getD_eq_getElem pts 3 9999 (by omega), hpt3]
    have hpt_ring : ∀ s < M.nTop + M.nBot, pts.getD (4 + s) 9999 = pts.getD (4 + s) 0 := by
      intro s hs
      rw [list_getD_eq_getElem pts (4 + s) 9999 (by omega), list_getD_eq_getElem pts (4 + s) 0 (by omega)]
    have hbot_col : ∀ t < M.nBot, TangleEngine.colFin botCan t = FastTangleExec.colFin wCan (M.nTop + t) := by
      intro t ht
      rw [FastTangleBridge.colFin_eq]
      apply Fin.ext
      change FastTangleExec.col botCan t = FastTangleExec.col wCan (M.nTop + t)
      dsimp only [botCan]
      rw [← FastTangleBridge.code_eq, ← FastTangleBridge.col_eq]
      exact DCheck.R2.col_code (fun s => FastTangleExec.col wCan (M.nTop + s))
        (fun s => by rw [← FastTangleBridge.col_eq]; exact DCheck.S1.col_lt wCan _) M.nBot t ht
    have hnd : (pts.drop 4).Nodup := (nodupNat_iff _).1 hnd_bool
    have hring_ge_m : ∀ s < M.nTop + M.nBot, M.mLocal ≤ pts.getD (4 + s) 0 := by
      intro s hs
      have hmem : pts[4 + s]'(by omega) ∈ pts.drop 4 := by
        have hdrop_get : (pts.drop 4)[s]'(by simp; omega) = pts[4 + s]'(by omega) := by simp
        rw [← hdrop_get]; exact List.getElem_mem _
      have hr := List.all_eq_true.1 hring_ge _ hmem
      simp only [Bool.and_eq_true, Nat.ble_eq] at hr
      rw [list_getD_eq_getElem pts (4 + s) 0 (by omega)]
      exact hr.1
    obtain ⟨_, _, htr_iff⟩ := traceProg_iff p htr
    rw [← FastTangleBridge.bimodHasExt_eq]
    constructor
    · -- Soundness
      rintro ⟨col, hVal, hcu1, hcv1, hcu2, hcv2, harc⟩
      rw [hpt0'] at hcu1; rw [hpt1'] at hcv1; rw [hpt2'] at hcu2; rw [hpt3'] at hcv2
      obtain ⟨colFull, hagree, hEdges⟩ := existForg_elim forg col ((htr_iff col).1 hVal)
      have hnot_forg_of_ge : ∀ v, M.mLocal ≤ v → forg.contains v = false := by
        intro v hv; apply contains_false_iff.2; intro hm
        have hf := List.all_eq_true.1 hforg_all v hm
        simp only [Bool.and_eq_true, Nat.blt_eq] at hf
        have := hf.1.1.1.1; omega
      have hpole_nf : ∀ v, (v = M.lu1 ∨ v = M.lv1 ∨ v = M.lu2 ∨ v = M.lv2) → forg.contains v = false := by
        intro v hv; apply contains_false_iff.2; intro hm
        have hf := List.all_eq_true.1 hforg_all v hm
        simp only [Bool.and_eq_true, bne_iff_ne] at hf
        rcases hv with rfl | rfl | rfl | rfl
        · exact hf.1.1.1.2 rfl
        · exact hf.1.1.2 rfl
        · exact hf.1.2 rfl
        · exact hf.2 rfl
      have hcu1' : colFull M.lu1 = cu1 := (hagree _ (hpole_nf _ (Or.inl rfl))).trans hcu1
      have hcv1' : colFull M.lv1 = cv1 := (hagree _ (hpole_nf _ (Or.inr (Or.inl rfl)))).trans hcv1
      have hcu2' : colFull M.lu2 = cu2 := (hagree _ (hpole_nf _ (Or.inr (Or.inr (Or.inl rfl))))).trans hcu2
      have hcv2' : colFull M.lv2 = cv2 := (hagree _ (hpole_nf _ (Or.inr (Or.inr (Or.inr rfl))))).trans hcv2
      have hBimodVal : TangleEngine.BimodValidCol M.toTE [] [] [] wCan botCan colFull := by
        refine ⟨?_, ?_, ?_⟩
        · intro a ha t ht
          dsimp only [FastTangleExec.BimodAtomSpec.toTE] at ha ht
          have hfa := List.all_eq_true.1 hfwd_atom a (List.mem_range.2 ha)
          simp only [Bool.and_eq_true] at hfa
          have hta_sz : a < M.topAdj.size := by simp at hm_ta; omega
          have hget_ta : topAdjL.getD a [] = (M.topAdj[a]'hta_sz).toList := by
            rw [list_getD_eq_getElem topAdjL a [] (by simp [topAdjL]; omega)]; simp [topAdjL]
          have ht_mem : t ∈ topAdjL.getD a [] := by
            rw [hget_ta, Array.mem_toList_iff]; rw [getElem!_pos _ a hta_sz] at ht; exact ht
          have hed := List.all_eq_true.1 hfa.1.1 t ht_mem
          have hwf_a := List.all_eq_true.1 hadj_wf a (List.mem_range.2 ha)
          simp only [Bool.and_eq_true] at hwf_a
          have ht_lt : t < M.nTop := blt_iff.1 (List.all_eq_true.1 hwf_a.1.1 t ht_mem)
          rw [hpt_ring t (by omega)] at hed
          have hne := hasUndirEdge_sound hEdges hed
          have hrv_col : colFull (pts.getD (4 + t) 0) = TangleEngine.colFin wCan t := by
            rw [hagree _ (hnot_forg_of_ge _ (hring_ge_m t (by omega))), harc t (by omega)]; rfl
          exact ⟨fun hc => by simp at hc, fun _ => by rw [← hrv_col]; exact hne.symm⟩
        · intro a ha t ht
          dsimp only [FastTangleExec.BimodAtomSpec.toTE] at ha ht
          have hfa := List.all_eq_true.1 hfwd_atom a (List.mem_range.2 ha)
          simp only [Bool.and_eq_true] at hfa
          have hba_sz : a < M.botAdj.size := by simp at hm_ba; omega
          have hget_ba : botAdjL.getD a [] = (M.botAdj[a]'hba_sz).toList := by
            rw [list_getD_eq_getElem botAdjL a [] (by simp [botAdjL]; omega)]; simp [botAdjL]
          have ht_mem : t ∈ botAdjL.getD a [] := by
            rw [hget_ba, Array.mem_toList_iff]; rw [getElem!_pos _ a hba_sz] at ht; exact ht
          have hed := List.all_eq_true.1 hfa.1.2 t ht_mem
          have hwf_a := List.all_eq_true.1 hadj_wf a (List.mem_range.2 ha)
          simp only [Bool.and_eq_true] at hwf_a
          have ht_lt : t < M.nBot := blt_iff.1 (List.all_eq_true.1 hwf_a.1.2 t ht_mem)
          have h4_eq : 4 + M.nTop + t = 4 + (M.nTop + t) := by omega
          rw [h4_eq, hpt_ring (M.nTop + t) (by omega)] at hed
          have hne := hasUndirEdge_sound hEdges hed
          have hrv_col : colFull (pts.getD (4 + (M.nTop + t)) 0) = TangleEngine.colFin botCan t := by
            rw [hagree _ (hnot_forg_of_ge _ (hring_ge_m (M.nTop + t) (by omega))),
                harc (M.nTop + t) (by omega), hbot_col t ht_lt]
          exact ⟨fun hc => by simp at hc, fun _ => by rw [← hrv_col]; exact hne.symm⟩
        · intro a ha b hb hba
          dsimp only [FastTangleExec.BimodAtomSpec.toTE] at ha hb
          have hfa := List.all_eq_true.1 hfwd_atom a (List.mem_range.2 ha)
          simp only [Bool.and_eq_true] at hfa
          have hia_sz : a < M.intAdj.size := by simp at hm_ia; omega
          have hget_ia : intAdjL.getD a [] = (M.intAdj[a]'hia_sz).toList := by
            rw [list_getD_eq_getElem intAdjL a [] (by simp [intAdjL]; omega)]; simp [intAdjL]
          have hb_mem : b ∈ intAdjL.getD a [] := by
            rw [hget_ia, Array.mem_toList_iff]; rw [getElem!_pos _ a hia_sz] at hb; exact hb
          have hed := List.all_eq_true.1 hfa.2 b hb_mem
          have hble_f : Nat.ble a b = false := by
            cases h : Nat.ble a b
            · rfl
            · exfalso; have := ble_iff.1 h; omega
          rw [hble_f, Bool.false_or] at hed
          have hne := hasUndirEdge_sound hEdges hed
          exact ⟨fun hc => by simp at hc, fun _ => hne⟩
      rw [← hcu1', ← hcv1', ← hcu2', ← hcv2']
      exact TangleEngine.bimodHasExt_complete M.toTE [] [] [] wCan botCan colFull hBimodVal hu1 hv1 hu2 hv2
    · -- Completeness
      intro hExt
      obtain ⟨colsInt, hu1_eq, hv1_eq, hu2_eq, hv2_eq, hBimodVal⟩ :=
        TangleEngine.bimodHasExt_sound M.toTE [] [] [] wCan botCan cu1 cv1 cu2 cv2 hu1 hv1 hu2 hv2 hExt
      dsimp only [FastTangleExec.BimodAtomSpec.toTE] at hu1_eq hv1_eq hu2_eq hv2_eq
      let nTot := M.nTop + M.nBot
      let colFull : Nat → Color4 := fun v =>
        if v < M.mLocal then colsInt v
        else
          match (List.range nTot).find? (fun s => pts.getD (4 + s) 0 == v) with
          | some s => FastTangleExec.colFin wCan s
          | none => 0
      have hcol_int : ∀ a < M.mLocal, colFull a = colsInt a := fun a ha => ite_eq_left ha
      have hcol_ring : ∀ s < nTot, colFull (pts.getD (4 + s) 0) = FastTangleExec.colFin wCan s := by
        intro s hs
        have hge := hring_ge_m s hs
        have hnlt : ¬ (pts.getD (4 + s) 0 < M.mLocal) := by omega
        unfold colFull
        rw [ite_eq_right hnlt]
        cases hf : (List.range nTot).find? (fun s' => pts.getD (4 + s') 0 == pts.getD (4 + s) 0) with
        | none =>
            exfalso
            have := List.find?_eq_none.1 hf s (List.mem_range.2 hs)
            simp at this
        | some s' =>
            have hs'_mem := List.mem_of_find?_eq_some hf
            have hs'_b := list_find_some hf
            have hs'_eq : pts.getD (4 + s') 0 = pts.getD (4 + s) 0 := beq_iff_eq.1 hs'_b
            rw [List.mem_range] at hs'_mem
            have hdrop_inj : s' = s := by
              have h1 : (pts.drop 4)[s']'(by simp; omega) = pts.getD (4 + s') 0 := by
                rw [list_getD_eq_getElem pts (4 + s') 0 (by omega)]; simp
              have h2 : (pts.drop 4)[s]'(by simp; omega) = pts.getD (4 + s) 0 := by
                rw [list_getD_eq_getElem pts (4 + s) 0 (by omega)]; simp
              exact (List.Nodup.getElem_inj_iff hnd).1 (h1.trans (hs'_eq.trans h2.symm))
            rw [hdrop_inj]
      unfold isProperBimodPair at hPropPair
      simp only [Bool.and_eq_true] at hPropPair
      have hEdges : EdgesProper edges colFull := by
        intro ⟨x, y⟩ hmem
        have hal := List.all_eq_true.1 hconv (x, y) hmem
        unfold bimodAllowsEdge at hal
        simp only [Bool.or_eq_true, Bool.and_eq_true, Nat.blt_eq, List.any_eq_true,
          List.mem_range, beq_iff_eq] at hal
        rcases hal with ((((((⟨⟨hx_m, hy_m⟩, hxy_int⟩ | ⟨hx_m, t, ht_mem, hty⟩) | ⟨hy_m, t, ht_mem, htx⟩) |
            ⟨hx_m, t, ht_mem, hby⟩) | ⟨hy_m, t, ht_mem, hbx⟩) | ⟨s, hs_lt, htop_arc⟩) | ⟨s, hs_lt, hbot_arc⟩)
        · rw [hcol_int x hx_m, hcol_int y hy_m]
          rcases hxy_int with ⟨hxy, hx_in_y⟩ | ⟨hyx, hy_in_x⟩
          · have hia_y : y < M.intAdj.size := by simp at hm_ia; omega
            have hx_arr : x ∈ M.toTE.intAdj[y]! := by
              have hget : intAdjL.getD y [] = (M.intAdj[y]'hia_y).toList := by
                rw [list_getD_eq_getElem intAdjL y [] (by simp [intAdjL]; omega)]; simp [intAdjL]
              have hmemL := List.contains_iff_mem.1 hx_in_y
              rw [hget, Array.mem_toList_iff] at hmemL
              dsimp only [FastTangleExec.BimodAtomSpec.toTE]
              rwa [getElem!_pos _ y hia_y]
            exact (hBimodVal.2.2 y hy_m x hx_arr hxy).2 rfl
          · have hia_x : x < M.intAdj.size := by simp at hm_ia; omega
            have hy_arr : y ∈ M.toTE.intAdj[x]! := by
              have hget : intAdjL.getD x [] = (M.intAdj[x]'hia_x).toList := by
                rw [list_getD_eq_getElem intAdjL x [] (by simp [intAdjL]; omega)]; simp [intAdjL]
              have hmemL := List.contains_iff_mem.1 hy_in_x
              rw [hget, Array.mem_toList_iff] at hmemL
              dsimp only [FastTangleExec.BimodAtomSpec.toTE]
              rwa [getElem!_pos _ x hia_x]
            exact ((hBimodVal.2.2 x hx_m y hy_arr hyx).2 rfl).symm
        · have hwf_x := List.all_eq_true.1 hadj_wf x (List.mem_range.2 hx_m)
          simp only [Bool.and_eq_true] at hwf_x
          have ht_lt : t < M.nTop := blt_iff.1 (List.all_eq_true.1 hwf_x.1.1 t ht_mem)
          rw [hpt_ring t (by omega)] at hty; subst hty
          rw [hcol_int x hx_m, hcol_ring t (by omega)]
          have hta_x : x < M.topAdj.size := by simp at hm_ta; omega
          have ht_arr : t ∈ M.toTE.topAdj[x]! := by
            have hget : topAdjL.getD x [] = (M.topAdj[x]'hta_x).toList := by
              rw [list_getD_eq_getElem topAdjL x [] (by simp [topAdjL]; omega)]; simp [topAdjL]
            rw [hget, Array.mem_toList_iff] at ht_mem
            dsimp only [FastTangleExec.BimodAtomSpec.toTE]
            rwa [getElem!_pos _ x hta_x]
          have hne := (hBimodVal.1 x hx_m t ht_arr).2 rfl
          intro heq; apply hne; exact Fin.ext (congrArg Fin.val heq.symm)
        · have hwf_y := List.all_eq_true.1 hadj_wf y (List.mem_range.2 hy_m)
          simp only [Bool.and_eq_true] at hwf_y
          have ht_lt : t < M.nTop := blt_iff.1 (List.all_eq_true.1 hwf_y.1.1 t ht_mem)
          rw [hpt_ring t (by omega)] at htx; subst htx
          rw [hcol_int y hy_m, hcol_ring t (by omega)]
          have hta_y : y < M.topAdj.size := by simp at hm_ta; omega
          have ht_arr : t ∈ M.toTE.topAdj[y]! := by
            have hget : topAdjL.getD y [] = (M.topAdj[y]'hta_y).toList := by
              rw [list_getD_eq_getElem topAdjL y [] (by simp [topAdjL]; omega)]; simp [topAdjL]
            rw [hget, Array.mem_toList_iff] at ht_mem
            dsimp only [FastTangleExec.BimodAtomSpec.toTE]
            rwa [getElem!_pos _ y hta_y]
          have hne := (hBimodVal.1 y hy_m t ht_arr).2 rfl
          intro heq; apply hne; exact Fin.ext (congrArg Fin.val heq)
        · have hwf_x := List.all_eq_true.1 hadj_wf x (List.mem_range.2 hx_m)
          simp only [Bool.and_eq_true] at hwf_x
          have ht_lt : t < M.nBot := blt_iff.1 (List.all_eq_true.1 hwf_x.1.2 t ht_mem)
          have h4_eq : 4 + M.nTop + t = 4 + (M.nTop + t) := by omega
          rw [h4_eq, hpt_ring (M.nTop + t) (by omega)] at hby; subst hby
          rw [hcol_int x hx_m, hcol_ring (M.nTop + t) (by omega), ← hbot_col t ht_lt]
          have hba_x : x < M.botAdj.size := by simp at hm_ba; omega
          have ht_arr : t ∈ M.toTE.botAdj[x]! := by
            have hget : botAdjL.getD x [] = (M.botAdj[x]'hba_x).toList := by
              rw [list_getD_eq_getElem botAdjL x [] (by simp [botAdjL]; omega)]; simp [botAdjL]
            rw [hget, Array.mem_toList_iff] at ht_mem
            dsimp only [FastTangleExec.BimodAtomSpec.toTE]
            rwa [getElem!_pos _ x hba_x]
          exact ((hBimodVal.2.1 x hx_m t ht_arr).2 rfl).symm
        · have hwf_y := List.all_eq_true.1 hadj_wf y (List.mem_range.2 hy_m)
          simp only [Bool.and_eq_true] at hwf_y
          have ht_lt : t < M.nBot := blt_iff.1 (List.all_eq_true.1 hwf_y.1.2 t ht_mem)
          have h4_eq : 4 + M.nTop + t = 4 + (M.nTop + t) := by omega
          rw [h4_eq, hpt_ring (M.nTop + t) (by omega)] at hbx; subst hbx
          rw [hcol_int y hy_m, hcol_ring (M.nTop + t) (by omega), ← hbot_col t ht_lt]
          have hba_y : y < M.botAdj.size := by simp at hm_ba; omega
          have ht_arr : t ∈ M.toTE.botAdj[y]! := by
            have hget : botAdjL.getD y [] = (M.botAdj[y]'hba_y).toList := by
              rw [list_getD_eq_getElem botAdjL y [] (by simp [botAdjL]; omega)]; simp [botAdjL]
            rw [hget, Array.mem_toList_iff] at ht_mem
            dsimp only [FastTangleExec.BimodAtomSpec.toTE]
            rwa [getElem!_pos _ y hba_y]
          exact (hBimodVal.2.1 y hy_m t ht_arr).2 rfl
        · have hs0 : s < nTot := by omega
          have hs1 : s + 1 < nTot := by omega
          have h4s1 : 4 + s + 1 = 4 + (s + 1) := by omega
          rw [h4s1, hpt_ring s hs0, hpt_ring (s + 1) hs1] at htop_arc
          have hprop_s := List.all_eq_true.1 hPropPair.1 s (List.mem_range.2 hs_lt)
          simp only [bne_iff_ne] at hprop_s
          rcases htop_arc with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
          · rw [hcol_ring s hs0, hcol_ring (s + 1) hs1]
            intro heq; exact hprop_s (congrArg Fin.val heq)
          · rw [hcol_ring s hs0, hcol_ring (s + 1) hs1]
            intro heq; exact hprop_s (congrArg Fin.val heq.symm)
        · have hs0 : M.nTop + s < nTot := by omega
          have hs1 : M.nTop + s + 1 < nTot := by omega
          have h4a : 4 + M.nTop + s = 4 + (M.nTop + s) := by omega
          have h4b : 4 + M.nTop + s + 1 = 4 + (M.nTop + s + 1) := by omega
          rw [h4b, h4a, hpt_ring (M.nTop + s) hs0, hpt_ring (M.nTop + s + 1) hs1] at hbot_arc
          have hprop_s := List.all_eq_true.1 hPropPair.2 s (List.mem_range.2 hs_lt)
          simp only [bne_iff_ne] at hprop_s
          have hadd1 : M.nTop + s + 1 = M.nTop + (s + 1) := by omega
          rcases hbot_arc with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
          · rw [hcol_ring (M.nTop + s) hs0, hcol_ring (M.nTop + s + 1) hs1, hadd1]
            intro heq; exact hprop_s (congrArg Fin.val heq)
          · rw [hcol_ring (M.nTop + s) hs0, hcol_ring (M.nTop + s + 1) hs1, hadd1]
            intro heq; exact hprop_s (congrArg Fin.val heq.symm)
      refine ⟨colFull, (htr_iff colFull).2 (existForg_of_self forg colFull hEdges),
        ?_, ?_, ?_, ?_, hcol_ring⟩
      · rw [hpt0', hcol_int M.lu1 hu1, hu1_eq]
      · rw [hpt1', hcol_int M.lv1 hv1, hv1_eq]
      · rw [hpt2', hcol_int M.lu2 hu2, hu2_eq]
      · rw [hpt3', hcol_int M.lv2 hv2, hv2_eq]

private theorem code_congr_lt (f g : Nat → Nat) :
    ∀ k, (∀ s < k, f s = g s) → FastTangleExec.code f k = FastTangleExec.code g k
  | 0, _ => rfl
  | k + 1, hfg => by
      unfold FastTangleExec.code
      rw [code_congr_lt f g k (fun s hs => hfg s (by omega)), hfg k (by omega)]

private theorem capExtAux_with_table (C : CapAtomSpec) (tbl : Array (Nat × Nat))
    (eqR eqI : List (Nat × Nat)) (arcCode : Nat) (cu cv : FastTangleExec.Col4) :
    ∀ f cols, FastTangleExec.capExtAux { C with canonTable := tbl } eqR eqI arcCode cu cv f cols =
      FastTangleExec.capExtAux C eqR eqI arcCode cu cv f cols
  | 0, _ => rfl
  | f + 1, cols => by
      unfold FastTangleExec.capExtAux
      dsimp only
      congr 1; funext x; congr 1
      exact capExtAux_with_table C tbl eqR eqI arcCode cu cv f (cols.push x)

private theorem capHasExt_with_table (C : CapAtomSpec) (tbl : Array (Nat × Nat)) :
    FastTangleExec.capHasExt { C with canonTable := tbl } = FastTangleExec.capHasExt C := by
  funext eqR eqI arcCode cu cv
  exact capExtAux_with_table C tbl eqR eqI arcCode cu cv C.mLocal #[]

private theorem bimodExtAux_with_table (M : BimodAtomSpec) (tbl : Array (Nat × Array Nat))
    (eqT eqB eqI : List (Nat × Nat)) (topCode botCode : Nat) (cu1 cv1 cu2 cv2 : FastTangleExec.Col4) :
    ∀ f cols, FastTangleExec.bimodExtAux { M with canonTable := tbl } eqT eqB eqI topCode botCode cu1 cv1 cu2 cv2 f cols =
      FastTangleExec.bimodExtAux M eqT eqB eqI topCode botCode cu1 cv1 cu2 cv2 f cols
  | 0, _ => rfl
  | f + 1, cols => by
      unfold FastTangleExec.bimodExtAux
      dsimp only
      congr 1; funext x; congr 1
      exact bimodExtAux_with_table M tbl eqT eqB eqI topCode botCode cu1 cv1 cu2 cv2 f (cols.push x)

private theorem bimodHasExt_with_table (M : BimodAtomSpec) (tbl : Array (Nat × Array Nat)) :
    FastTangleExec.bimodHasExt { M with canonTable := tbl } = FastTangleExec.bimodHasExt M := by
  funext eqT eqB eqI topCode botCode cu1 cv1 cu2 cv2
  exact bimodExtAux_with_table M tbl eqT eqB eqI topCode botCode cu1 cv1 cu2 cv2 M.mLocal #[]

private theorem decodeRow16_testBit (m256 : Nat) (cu1 cv1 cu2 cv2 : FastTangleExec.Col4) :
    FastTangleExec.transOfArr16 (decodeRow16 m256) cu1 cv1 cu2 cv2 =
      m256.testBit (16 * FastTangleExec.poleBit cu1 cv1 + FastTangleExec.poleBit cu2 cv2) := by
  unfold FastTangleExec.transOfArr16 decodeRow16
  set p1 := FastTangleExec.poleBit cu1 cv1
  set p2 := FastTangleExec.poleBit cu2 cv2
  have hp1 : p1 < 16 := by dsimp only [p1, FastTangleExec.poleBit]; have := cu1.isLt; have := cv1.isLt; omega
  have hp2 : p2 < 16 := by dsimp only [p2, FastTangleExec.poleBit]; have := cu2.isLt; have := cv2.isLt; omega
  have hget : ((Array.range 16).map fun r => (m256 >>> (16 * r)) % 65536).getD p1 0 =
      (m256 >>> (16 * p1)) % 65536 := by
    simp [Array.getD, hp1]
  rw [hget, show (65536 : Nat) = 2 ^ 16 from rfl, Nat.testBit_mod_two_pow]
  simp [hp2, Nat.testBit_shiftRight]

private theorem synthCapAtom_valid {C : CapAtomSpec} {pts : List Nat} {p : K3Prog}
    (hCov : checkCapProgCover C pts p = true) :
    FastTangleExec.checkCapAtomValid
      { C with canonTable := if startsFromSeedK3 p then synthCapCanonTablePure C.nRing pts p else #[] } = true := by
  have hCovCopy := hCov
  unfold checkCapProgCover at hCovCopy
  cases htr : traceProg p with
  | none => simp [htr] at hCovCopy
  | some fe =>
    rcases fe with ⟨_, _⟩
    rw [htr] at hCovCopy
    dsimp only at hCovCopy
    repeat rw [Bool.and_eq_true] at hCovCopy
    repeat rw [and_assoc] at hCovCopy
    rcases hCovCopy with ⟨hseed, hm_ra, _, hpu, hpv, hadj_wf, hpts_len, _, _, hpts_live, _, _, _, _, _, _⟩
    replace hm_ra := ble_iff.1 hm_ra
    replace hpu := blt_iff.1 hpu
    replace hpv := blt_iff.1 hpv
    replace hpts_len := beq_iff_eq.1 hpts_len
    rw [ite_eq_left hseed]
    let items := capProgItems C.nRing pts p
    let tblL := foldMaskTbl items
    obtain ⟨hpw, hiff, hex⟩ := foldMaskTbl_spec items
    obtain ⟨hfr_snd, hfr_cmp⟩ := frontier_eval_iff_validProgColoring p
    have hpt_live : ∀ idx < pts.length, pts.getD idx 0 ∈ liveVars p := by
      intro idx hidx
      rw [list_getD_eq_getElem pts idx 0 hidx]
      exact List.contains_iff_mem.1 (List.all_eq_true.1 hpts_live _ (List.getElem_mem hidx))
    have hitems_sound : ∀ wCan (cu cv : FastTangleExec.Col4),
        (wCan, FastTangleExec.poleBit cu cv) ∈ items →
          FastTangleExec.capHasExt C [] [] wCan cu cv = true := by
      intro wCan cu cv hmem
      unfold items capProgItems at hmem
      simp only [List.mem_flatMap, List.mem_filterMap] at hmem
      obtain ⟨st, hst, σ, hσ, hsome⟩ := hmem
      split_ifs at hsome with hcan_prop
      simp only [Option.some.injEq, Prod.mk.injEq] at hsome
      rcases hsome with ⟨rfl, hbit_eq⟩
      simp only [Bool.and_eq_true] at hcan_prop
      rw [← cap_prog_iff_hasExt hCov hcan_prop.2]
      let col0 : Nat → Color4 := fun v => applyPermTuple σ ((lookupCol st v).getD 0)
      have hbit_vals : (col0 (pts.getD 0 0)).val = cu.val ∧ (col0 (pts.getD 1 0)).val = cv.val := by
        unfold FastTangleExec.poleBit at hbit_eq
        change 4 * (col0 (pts.getD 0 0)).val + (col0 (pts.getD 1 0)).val = 4 * cu.val + cv.val at hbit_eq
        have h1 : (col0 (pts.getD 0 0)).val < 4 := (col0 _).isLt
        have h2 : (col0 (pts.getD 1 0)).val < 4 := (col0 _).isLt
        have h3 : cu.val < 4 := cu.isLt
        have h4 : cv.val < 4 := cv.isLt
        omega
      refine ⟨col0, hfr_snd st hst σ hσ, Fin.ext hbit_vals.1, Fin.ext hbit_vals.2, ?_⟩
      intro s hs
      apply Fin.ext
      change (col0 (pts.getD (2 + s) 0)).val =
        FastTangleExec.col (FastTangleExec.code (fun s' => (col0 (pts.getD (2 + s') 0)).val) C.nRing) s
      symm
      rw [← FastTangleBridge.code_eq, ← FastTangleBridge.col_eq]
      exact DCheck.R2.col_code (fun s' => (col0 (pts.getD (2 + s') 0)).val)
        (fun s' => (col0 _).isLt) C.nRing s hs
    have hitems_complete : ∀ wCan ∈ FastTangleExec.allCanonArcs C.nRing,
        isProperOpenArc C.nRing wCan = true →
        ∀ (cu cv : FastTangleExec.Col4),
          FastTangleExec.capHasExt C [] [] wCan cu cv = true →
          (wCan, FastTangleExec.poleBit cu cv) ∈ items := by
      intro wCan hw_mem hprop cu cv hExt
      obtain ⟨hcan, hcode_id⟩ := mem_allCanonArcs_spec hw_mem
      obtain ⟨col, hVal, hcu, hcv, harc⟩ := (cap_prog_iff_hasExt hCov hprop cu cv).2 hExt
      obtain ⟨st, hst, σ, hσ, hlive_eq⟩ := hfr_cmp col hVal
      unfold items capProgItems
      simp only [List.mem_flatMap, List.mem_filterMap]
      refine ⟨st, hst, σ, hσ, ?_⟩
      have hcode_eq : FastTangleExec.code
          (fun s => (applyPermTuple σ ((lookupCol st (pts.getD (2 + s) 0)).getD 0)).val) C.nRing = wCan := by
        rw [code_congr_lt _ (fun s => FastTangleExec.col wCan s) C.nRing (fun s hs => by
          rw [hlive_eq _ (hpt_live (2 + s) (by omega)), harc s hs]; rfl), hcode_id]
      rw [hcode_eq]
      have hcond : (isCanonArc C.nRing wCan && isProperOpenArc C.nRing wCan) = true := by
        simp [hcan, hprop]
      rw [ite_eq_left hcond, Option.some.injEq, Prod.mk.injEq]
      refine ⟨rfl, ?_⟩
      rw [hlive_eq _ (hpt_live 0 (by omega)), hlive_eq _ (hpt_live 1 (by omega)), hcu, hcv]
      rfl
    unfold FastTangleExec.checkCapAtomValid
    simp only [capHasExt_with_table, Bool.and_eq_true, decide_eq_true_eq]
    have hra_sz : C.mLocal ≤ C.ringAdj.size := by simp at hm_ra; exact hm_ra
    refine ⟨⟨⟨⟨⟨hra_sz, hpu⟩, hpv⟩, ?_⟩, ?_⟩, ?_⟩
    · rw [List.all_eq_true]
      intro a ha
      rw [List.mem_range] at ha
      have hwf_a := List.all_eq_true.1 hadj_wf a (List.mem_range.2 ha)
      simp only [Bool.and_eq_true] at hwf_a
      rw [Array.all_eq_true]
      intro idx hidx
      have ha_sz : a < C.ringAdj.size := by omega
      have hmemL : (C.ringAdj[a]!)[idx] ∈ (C.ringAdj.toList.map Array.toList).getD a [] := by
        rw [list_getD_eq_getElem _ a [] (by simp; omega)]
        simp [ha_sz]
      exact decide_eq_true (blt_iff.1 (List.all_eq_true.1 hwf_a.1 _ hmemL))
    · rw [List.all_eq_true]
      intro idx hidx
      rw [List.mem_range] at hidx
      have htbl_eq : synthCapCanonTablePure C.nRing pts p = tblL.toArray := rfl
      rw [htbl_eq] at hidx ⊢
      have hidx_L : idx < tblL.length := by simpa using hidx
      have hget : (tblL.toArray)[idx]! = tblL[idx]'hidx_L := by simp [hidx_L]
      rw [hget]
      rcases hpair : tblL[idx]'hidx_L with ⟨wCan, mNat⟩
      dsimp only
      rw [fin4All_iff]; intro cu; rw [fin4All_iff]; intro cv
      rw [Bool.or_eq_true, Bool.not_eq_true']
      by_cases hmbit : FastTangleExec.maskOfNat16 mNat cu cv = true
      · right
        have hmem_tbl : (wCan, mNat) ∈ tblL := by rw [← hpair]; exact List.getElem_mem hidx_L
        exact hitems_sound wCan cu cv ((hiff wCan mNat (FastTangleExec.poleBit cu cv) hmem_tbl).1 hmbit)
      · left; exact Bool.eq_false_iff.2 hmbit
    · rw [List.all_eq_true]
      intro wCan hw_mem
      by_cases hprop : isProperOpenArc C.nRing wCan = true
      · simp only [hprop, Bool.not_true, Bool.false_eq_true, ↓reduceIte]
        by_cases hnoExt : (FastTangleExec.Perm4.fin4All fun cu =>
            FastTangleExec.Perm4.fin4All fun cv => !FastTangleExec.capHasExt C [] [] wCan cu cv) = true
        · simp [hnoExt]
        · simp only [hnoExt, Bool.false_eq_true, ↓reduceIte]
          have hex_pair : ∃ cu cv : FastTangleExec.Col4, FastTangleExec.capHasExt C [] [] wCan cu cv = true := by
            by_contra hall_false
            apply hnoExt
            rw [fin4All_iff]; intro cu; rw [fin4All_iff]; intro cv
            rw [Bool.not_eq_true']
            apply Bool.eq_false_iff.2
            intro ht; exact hall_false ⟨cu, cv, ht⟩
          obtain ⟨cu0, cv0, hExt0⟩ := hex_pair
          obtain ⟨mGot, hmGot_mem⟩ := hex wCan (FastTangleExec.poleBit cu0 cv0)
            (hitems_complete wCan hw_mem hprop cu0 cv0 hExt0)
          have htbl_map : synthCapCanonTablePure C.nRing pts p = (tblL.map id).toArray := by
            simp [synthCapCanonTablePure, foldMaskTbl, tblL, items]
          obtain ⟨bidx, hbsearch⟩ := bsearch_map_toArray hpw id (fun _ => rfl) hmGot_mem
          rw [htbl_map, hbsearch]
          dsimp only [id]
          rw [fin4All_iff]; intro cu; rw [fin4All_iff]; intro cv
          rw [Bool.or_eq_true, Bool.not_eq_true']
          by_cases hExt : FastTangleExec.capHasExt C [] [] wCan cu cv = true
          · right
            exact (hiff wCan mGot (FastTangleExec.poleBit cu cv) hmGot_mem).2
              (hitems_complete wCan hw_mem hprop cu cv hExt)
          · left; exact Bool.eq_false_iff.2 hExt
      · have hpf : isProperOpenArc C.nRing wCan = false := Bool.eq_false_iff.2 hprop
        simp [hpf]

private theorem synthBimodAtom_valid {M : BimodAtomSpec} {pts : List Nat} {p : K3Prog}
    (hCov : checkBimodProgCover M pts p = true) :
    FastTangleExec.checkBimodAtomValid
      { M with canonTable := if startsFromSeedK3 p then synthBimodCanonTablePure M.nTop M.nBot pts p else #[] } = true := by
  have hCovCopy := hCov
  unfold checkBimodProgCover at hCovCopy
  cases htr : traceProg p with
  | none => simp [htr] at hCovCopy
  | some fe =>
    rcases fe with ⟨_, _⟩
    rw [htr] at hCovCopy
    dsimp only at hCovCopy
    repeat rw [Bool.and_eq_true] at hCovCopy
    repeat rw [and_assoc] at hCovCopy
    rcases hCovCopy with ⟨hseed, hm_ta, hm_ba, _, hu1, hv1, hu2, hv2, hadj_wf, hpts_len,
      _, _, _, _, hpts_live, _, _, _, _, _, _, _⟩
    replace hm_ta := ble_iff.1 hm_ta
    replace hm_ba := ble_iff.1 hm_ba
    replace hu1 := blt_iff.1 hu1
    replace hv1 := blt_iff.1 hv1
    replace hu2 := blt_iff.1 hu2
    replace hv2 := blt_iff.1 hv2
    replace hpts_len := beq_iff_eq.1 hpts_len
    rw [ite_eq_left hseed]
    let nTot := M.nTop + M.nBot
    let items := bimodProgItems M.nTop M.nBot pts p
    let tblL := foldMaskTbl items
    obtain ⟨hpw, hiff, hex⟩ := foldMaskTbl_spec items
    obtain ⟨hfr_snd, hfr_cmp⟩ := frontier_eval_iff_validProgColoring p
    have hpt_live : ∀ idx < pts.length, pts.getD idx 0 ∈ liveVars p := by
      intro idx hidx
      rw [list_getD_eq_getElem pts idx 0 hidx]
      exact List.contains_iff_mem.1 (List.all_eq_true.1 hpts_live _ (List.getElem_mem hidx))
    have hitems_sound : ∀ wCan (cu1 cv1 cu2 cv2 : FastTangleExec.Col4),
        (wCan, 16 * FastTangleExec.poleBit cu1 cv1 + FastTangleExec.poleBit cu2 cv2) ∈ items →
          FastTangleExec.bimodHasExt M [] [] [] wCan
            (FastTangleExec.code (fun s => FastTangleExec.col wCan (M.nTop + s)) M.nBot)
            cu1 cv1 cu2 cv2 = true := by
      intro wCan cu1 cv1 cu2 cv2 hmem
      unfold items bimodProgItems at hmem
      simp only [List.mem_flatMap, List.mem_filterMap] at hmem
      obtain ⟨st, hst, σ, hσ, hsome⟩ := hmem
      split_ifs at hsome with hcan_prop
      simp only [Option.some.injEq, Prod.mk.injEq] at hsome
      rcases hsome with ⟨rfl, hbit_eq⟩
      simp only [Bool.and_eq_true] at hcan_prop
      rw [← bimod_prog_iff_hasExt hCov hcan_prop.2]
      let col0 : Nat → Color4 := fun v => applyPermTuple σ ((lookupCol st v).getD 0)
      have hbit_vals :
          (col0 (pts.getD 0 0)).val = cu1.val ∧ (col0 (pts.getD 1 0)).val = cv1.val ∧
          (col0 (pts.getD 2 0)).val = cu2.val ∧ (col0 (pts.getD 3 0)).val = cv2.val := by
        unfold FastTangleExec.poleBit at hbit_eq
        change 16 * (4 * (col0 (pts.getD 0 0)).val + (col0 (pts.getD 1 0)).val) +
          (4 * (col0 (pts.getD 2 0)).val + (col0 (pts.getD 3 0)).val) =
          16 * (4 * cu1.val + cv1.val) + (4 * cu2.val + cv2.val) at hbit_eq
        have := (col0 (pts.getD 0 0)).isLt; have := (col0 (pts.getD 1 0)).isLt
        have := (col0 (pts.getD 2 0)).isLt; have := (col0 (pts.getD 3 0)).isLt
        have := cu1.isLt; have := cv1.isLt; have := cu2.isLt; have := cv2.isLt
        omega
      refine ⟨col0, hfr_snd st hst σ hσ,
        Fin.ext hbit_vals.1, Fin.ext hbit_vals.2.1, Fin.ext hbit_vals.2.2.1, Fin.ext hbit_vals.2.2.2, ?_⟩
      intro s hs
      apply Fin.ext
      change (col0 (pts.getD (4 + s) 0)).val =
        FastTangleExec.col (FastTangleExec.code (fun s' => (col0 (pts.getD (4 + s') 0)).val) nTot) s
      symm
      rw [← FastTangleBridge.code_eq, ← FastTangleBridge.col_eq]
      exact DCheck.R2.col_code (fun s' => (col0 (pts.getD (4 + s') 0)).val)
        (fun s' => (col0 _).isLt) nTot s hs
    have hitems_complete : ∀ wCan ∈ FastTangleExec.allCanonArcs nTot,
        isProperBimodPair M.nTop M.nBot wCan = true →
        ∀ (cu1 cv1 cu2 cv2 : FastTangleExec.Col4),
          FastTangleExec.bimodHasExt M [] [] [] wCan
            (FastTangleExec.code (fun s => FastTangleExec.col wCan (M.nTop + s)) M.nBot)
            cu1 cv1 cu2 cv2 = true →
          (wCan, 16 * FastTangleExec.poleBit cu1 cv1 + FastTangleExec.poleBit cu2 cv2) ∈ items := by
      intro wCan hw_mem hprop cu1 cv1 cu2 cv2 hExt
      obtain ⟨hcan, hcode_id⟩ := mem_allCanonArcs_spec hw_mem
      obtain ⟨col, hVal, hcu1, hcv1, hcu2, hcv2, harc⟩ :=
        (bimod_prog_iff_hasExt hCov hprop cu1 cv1 cu2 cv2).2 hExt
      obtain ⟨st, hst, σ, hσ, hlive_eq⟩ := hfr_cmp col hVal
      unfold items bimodProgItems
      simp only [List.mem_flatMap, List.mem_filterMap]
      refine ⟨st, hst, σ, hσ, ?_⟩
      have hcode_eq : FastTangleExec.code
          (fun s => (applyPermTuple σ ((lookupCol st (pts.getD (4 + s) 0)).getD 0)).val) nTot = wCan := by
        rw [code_congr_lt _ (fun s => FastTangleExec.col wCan s) nTot (fun s hs => by
          rw [hlive_eq _ (hpt_live (4 + s) (by omega)), harc s hs]; rfl), hcode_id]
      rw [hcode_eq]
      have hcond : (isCanonArc nTot wCan && isProperBimodPair M.nTop M.nBot wCan) = true := by
        simp [hcan, hprop]
      rw [ite_eq_left hcond, Option.some.injEq, Prod.mk.injEq]
      refine ⟨rfl, ?_⟩
      rw [hlive_eq _ (hpt_live 0 (by omega)), hlive_eq _ (hpt_live 1 (by omega)),
          hlive_eq _ (hpt_live 2 (by omega)), hlive_eq _ (hpt_live 3 (by omega)),
          hcu1, hcv1, hcu2, hcv2]
      rfl
    unfold FastTangleExec.checkBimodAtomValid
    simp only [bimodHasExt_with_table, Bool.and_eq_true, decide_eq_true_eq]
    have hta_sz : M.mLocal ≤ M.topAdj.size := by simp at hm_ta; exact hm_ta
    have hba_sz : M.mLocal ≤ M.botAdj.size := by simp at hm_ba; exact hm_ba
    refine ⟨⟨⟨⟨⟨⟨⟨⟨hta_sz, hba_sz⟩, hu1⟩, hv1⟩, hu2⟩, hv2⟩, ?_⟩, ?_⟩, ?_⟩
    · rw [List.all_eq_true]
      intro a ha
      rw [List.mem_range] at ha
      have hwf_a := List.all_eq_true.1 hadj_wf a (List.mem_range.2 ha)
      simp only [Bool.and_eq_true] at hwf_a
      rw [Bool.and_eq_true]
      refine ⟨?_, ?_⟩
      · rw [Array.all_eq_true]; intro idx hidx
        have ha_sz : a < M.topAdj.size := by omega
        have hmemL : (M.topAdj[a]!)[idx] ∈ (M.topAdj.toList.map Array.toList).getD a [] := by
          rw [list_getD_eq_getElem _ a [] (by simp; omega)]; simp [ha_sz]
        exact decide_eq_true (blt_iff.1 (List.all_eq_true.1 hwf_a.1.1 _ hmemL))
      · rw [Array.all_eq_true]; intro idx hidx
        have ha_sz : a < M.botAdj.size := by omega
        have hmemL : (M.botAdj[a]!)[idx] ∈ (M.botAdj.toList.map Array.toList).getD a [] := by
          rw [list_getD_eq_getElem _ a [] (by simp; omega)]; simp [ha_sz]
        exact decide_eq_true (blt_iff.1 (List.all_eq_true.1 hwf_a.1.2 _ hmemL))
    · rw [List.all_eq_true]
      intro idx hidx
      rw [List.mem_range] at hidx
      let rowFn : Nat × Nat → Nat × Array Nat := fun (k, m256) => (k, decodeRow16 m256)
      have htbl_eq : synthBimodCanonTablePure M.nTop M.nBot pts p = (tblL.map rowFn).toArray := rfl
      rw [htbl_eq] at hidx ⊢
      have hidx_L : idx < tblL.length := by simpa using hidx
      have hget : ((tblL.map rowFn).toArray)[idx]! = rowFn (tblL[idx]'hidx_L) := by simp [hidx_L]
      rw [hget]
      rcases hpair : tblL[idx]'hidx_L with ⟨wCan, m256⟩
      dsimp only [rowFn]
      rw [fin4All_iff]; intro cu1; rw [fin4All_iff]; intro cv1
      rw [fin4All_iff]; intro cu2; rw [fin4All_iff]; intro cv2
      rw [Bool.or_eq_true, Bool.not_eq_true', decodeRow16_testBit]
      by_cases hmbit : m256.testBit (16 * FastTangleExec.poleBit cu1 cv1 + FastTangleExec.poleBit cu2 cv2) = true
      · right
        have hmem_tbl : (wCan, m256) ∈ tblL := by rw [← hpair]; exact List.getElem_mem hidx_L
        exact hitems_sound wCan cu1 cv1 cu2 cv2 ((hiff wCan m256 _ hmem_tbl).1 hmbit)
      · left; exact Bool.eq_false_iff.2 hmbit
    · rw [List.all_eq_true]
      intro wCan hw_mem
      by_cases hprop : isProperBimodPair M.nTop M.nBot wCan = true
      · simp only [hprop, Bool.not_true, Bool.false_eq_true, ↓reduceIte]
        set botCan := FastTangleExec.code (fun s => FastTangleExec.col wCan (M.nTop + s)) M.nBot
        by_cases hnoExt : (FastTangleExec.Perm4.fin4All fun cu1 =>
            FastTangleExec.Perm4.fin4All fun cv1 =>
              FastTangleExec.Perm4.fin4All fun cu2 =>
                FastTangleExec.Perm4.fin4All fun cv2 =>
                  !FastTangleExec.bimodHasExt M [] [] [] wCan botCan cu1 cv1 cu2 cv2) = true
        · simp [hnoExt]
        · simp only [hnoExt, Bool.false_eq_true, ↓reduceIte]
          have hex_quad : ∃ cu1 cv1 cu2 cv2 : FastTangleExec.Col4,
              FastTangleExec.bimodHasExt M [] [] [] wCan botCan cu1 cv1 cu2 cv2 = true := by
            by_contra hall_false
            apply hnoExt
            rw [fin4All_iff]; intro cu1; rw [fin4All_iff]; intro cv1
            rw [fin4All_iff]; intro cu2; rw [fin4All_iff]; intro cv2
            rw [Bool.not_eq_true']
            apply Bool.eq_false_iff.2
            intro ht; exact hall_false ⟨cu1, cv1, cu2, cv2, ht⟩
          obtain ⟨cu1_0, cv1_0, cu2_0, cv2_0, hExt0⟩ := hex_quad
          obtain ⟨m256, hm_mem⟩ := hex wCan
            (16 * FastTangleExec.poleBit cu1_0 cv1_0 + FastTangleExec.poleBit cu2_0 cv2_0)
            (hitems_complete wCan hw_mem hprop cu1_0 cv1_0 cu2_0 cv2_0 hExt0)
          let rowFn : Nat × Nat → Nat × Array Nat := fun (k, m) => (k, decodeRow16 m)
          have htbl_map : synthBimodCanonTablePure M.nTop M.nBot pts p = (tblL.map rowFn).toArray := rfl
          obtain ⟨bidx, hbsearch⟩ := bsearch_map_toArray hpw rowFn (fun _ => rfl) hm_mem
          rw [htbl_map, hbsearch]
          dsimp only [rowFn]
          rw [fin4All_iff]; intro cu1; rw [fin4All_iff]; intro cv1
          rw [fin4All_iff]; intro cu2; rw [fin4All_iff]; intro cv2
          rw [Bool.or_eq_true, Bool.not_eq_true', decodeRow16_testBit]
          by_cases hExt : FastTangleExec.bimodHasExt M [] [] [] wCan botCan cu1 cv1 cu2 cv2 = true
          · right
            exact (hiff wCan m256 _ hm_mem).2
              (hitems_complete wCan hw_mem hprop cu1 cv1 cu2 cv2 hExt)
          · left; exact Bool.eq_false_iff.2 hExt
      · have hpf : isProperBimodPair M.nTop M.nBot wCan = false := Bool.eq_false_iff.2 hprop
        simp [hpf]

/-- **Pure Deductive `PrimeDictValid` Theorem (`0` `native_decide` axioms)**:
Derives `FastTangleExec.checkPrimeDictValid synthDict79FromSeedK3 = true` deductively from
`all79_progs_cover_atom_graphs` (`by decide`) without executing `checkPrimeDictValid` inside `native_decide`. -/
theorem synthDict79_valid_from_seedK3 :
    FastTangleExec.checkPrimeDictValid synthDict79FromSeedK3 = true := by
  have hAll := all79_progs_cover_atom_graphs
  unfold checkAll79ProgCover at hAll
  simp only [Bool.and_eq_true, beq_iff_eq] at hAll
  rcases hAll with ⟨⟨⟨⟨⟨⟨⟨⟨hcL_sz, hpL_sz⟩, hb_sz⟩, hpM_sz⟩, hcR_sz⟩, hpR_sz⟩, hallL⟩, hallM⟩, hallR⟩
  have hcL_arr : dict79Exec.capsL.size = 6 := by simpa using hcL_sz
  have hpL_arr : capsL_progs.size = 6 := by simpa using hpL_sz
  have hb_arr : dict79Exec.bimods.size = 42 := by simpa using hb_sz
  have hpM_arr : bimods79_progs.size = 42 := by simpa using hpM_sz
  have hcR_arr : dict79Exec.capsR.size = 31 := by simpa using hcR_sz
  have hpR_arr : capsR_progs.size = 31 := by simpa using hpR_sz
  unfold FastTangleExec.checkPrimeDictValid synthDict79FromSeedK3
  simp only [Bool.and_eq_true, Array.all_eq_true]
  refine ⟨⟨?_, ?_⟩, ?_⟩
  · intro i hi
    simp only [Array.size_map, Array.size_range] at hi
    have hcov_i := List.all_eq_true.1 hallL i (List.mem_range.2 hi)
    have hp_get : (capsL_progs.toList.map fun (pts, p) => (pts.toList, p)).getD i ([], .seedK3 0 0 0) =
        ((capsL_progs[i]'(by omega)).1.toList, (capsL_progs[i]'(by omega)).2) := by
      rw [list_getD_eq_getElem _ i _ (by simp [hpL_arr]; omega)]; simp
    have hc_get : dict79Exec.capsL.toList.getD i default = dict79Exec.capsL[i]'(by omega) := by
      rw [list_getD_eq_getElem _ i _ (by simp [hcL_arr]; omega)]; simp
    rw [hp_get, hc_get] at hcov_i
    have hmap_i : ((Array.range 6).map fun j =>
        let (pts, p) := capsL_progs[j]!
        let C := dict79Exec.capsL[j]!
        { C with canonTable := if startsFromSeedK3 p then synthCapCanonTablePure C.nRing pts.toList p else #[] })[i] =
      (let (pts, p) := capsL_progs[i]'(by omega)
       let C := dict79Exec.capsL[i]'(by omega)
       { C with canonTable := if startsFromSeedK3 p then synthCapCanonTablePure C.nRing pts.toList p else #[] }) := by
      simp [hi, hpL_arr, hcL_arr]
    rw [hmap_i]
    exact synthCapAtom_valid hcov_i
  · intro i hi
    simp only [Array.size_map, Array.size_range] at hi
    have hcov_i := List.all_eq_true.1 hallM i (List.mem_range.2 hi)
    have hp_get : (bimods79_progs.toList.map fun (pts, p) => (pts.toList, p)).getD i ([], .seedK3 0 0 0) =
        ((bimods79_progs[i]'(by omega)).1.toList, (bimods79_progs[i]'(by omega)).2) := by
      rw [list_getD_eq_getElem _ i _ (by simp [hpM_arr]; omega)]; simp
    have hm_get : dict79Exec.bimods.toList.getD i default = dict79Exec.bimods[i]'(by omega) := by
      rw [list_getD_eq_getElem _ i _ (by simp [hb_arr]; omega)]; simp
    rw [hp_get, hm_get] at hcov_i
    have hmap_i : ((Array.range 42).map fun j =>
        let (pts, p) := bimods79_progs[j]!
        let M := dict79Exec.bimods[j]!
        { M with canonTable := if startsFromSeedK3 p then synthBimodCanonTablePure M.nTop M.nBot pts.toList p else #[] })[i] =
      (let (pts, p) := bimods79_progs[i]'(by omega)
       let M := dict79Exec.bimods[i]'(by omega)
       { M with canonTable := if startsFromSeedK3 p then synthBimodCanonTablePure M.nTop M.nBot pts.toList p else #[] }) := by
      simp [hi, hpM_arr, hb_arr]
    rw [hmap_i]
    exact synthBimodAtom_valid hcov_i
  · intro i hi
    simp only [Array.size_map, Array.size_range] at hi
    have hcov_i := List.all_eq_true.1 hallR i (List.mem_range.2 hi)
    have hp_get : (capsR_progs.toList.map fun (pts, p) => (pts.toList, p)).getD i ([], .seedK3 0 0 0) =
        ((capsR_progs[i]'(by omega)).1.toList, (capsR_progs[i]'(by omega)).2) := by
      rw [list_getD_eq_getElem _ i _ (by simp [hpR_arr]; omega)]; simp
    have hc_get : dict79Exec.capsR.toList.getD i default = dict79Exec.capsR[i]'(by omega) := by
      rw [list_getD_eq_getElem _ i _ (by simp [hcR_arr]; omega)]; simp
    rw [hp_get, hc_get] at hcov_i
    have hmap_i : ((Array.range 31).map fun j =>
        let (pts, p) := capsR_progs[j]!
        let C := dict79Exec.capsR[j]!
        { C with canonTable := if startsFromSeedK3 p then synthCapCanonTablePure C.nRing pts.toList p else #[] })[i] =
      (let (pts, p) := capsR_progs[i]'(by omega)
       let C := dict79Exec.capsR[i]'(by omega)
       { C with canonTable := if startsFromSeedK3 p then synthCapCanonTablePure C.nRing pts.toList p else #[] }) := by
      simp [hi, hpR_arr, hcR_arr]
    rw [hmap_i]
    exact synthCapAtom_valid hcov_i

namespace PureSynthBridge

open SingleRuleK3 FastTangleExec FastTangleData633 K3SynthExec K3SynthPure79

/-! ### 1. Sorted Non-Zero Bitmask Table Extensionality & `ArcTrie` Specification -/

private theorem exists_testBit_of_ne_zero {m : Nat} (hm : m ≠ 0) : ∃ b, m.testBit b = true :=
  ⟨Nat.log2 m, Nat.testBit_log2 hm⟩

private theorem pairwise_key_unique {tbl : List (Nat × α)}
    (hpw : List.Pairwise (fun a b => a.1 < b.1) tbl)
    {w : Nat} {v1 v2 : α} (h1 : (w, v1) ∈ tbl) (h2 : (w, v2) ∈ tbl) : v1 = v2 := by
  induction tbl with
  | nil => cases h1
  | cons hd tl ih =>
      rw [List.pairwise_cons] at hpw
      rcases List.mem_cons.1 h1 with rfl | ht1 <;> rcases List.mem_cons.1 h2 with heq | ht2
      · exact (Prod.mk.inj heq).2.symm
      · exfalso; exact Nat.lt_irrefl w (hpw.1 (w, v2) ht2)
      · subst heq; exfalso; exact Nat.lt_irrefl w (hpw.1 (w, v1) ht1)
      · exact ih hpw.2 ht1 ht2

theorem sorted_nonzero_tbl_ext :
    ∀ (t1 t2 : List (Nat × Nat)),
      List.Pairwise (fun a b => a.1 < b.1) t1 →
      List.Pairwise (fun a b => a.1 < b.1) t2 →
      (∀ p ∈ t1, p.2 ≠ 0) →
      (∀ p ∈ t2, p.2 ≠ 0) →
      (∀ w b, (∃ m, (w, m) ∈ t1 ∧ m.testBit b = true) ↔ (∃ m, (w, m) ∈ t2 ∧ m.testBit b = true)) →
      t1 = t2
  | [], [], _, _, _, _, _ => rfl
  | [], (w2, m2) :: _, _, _, _, hnz2, hiff => by
      obtain ⟨b, hb⟩ := exists_testBit_of_ne_zero (hnz2 (w2, m2) List.mem_cons_self)
      obtain ⟨_, hm1, _⟩ := (hiff w2 b).2 ⟨m2, List.mem_cons_self, hb⟩
      cases hm1
  | (w1, m1) :: _, [], _, _, hnz1, _, hiff => by
      obtain ⟨b, hb⟩ := exists_testBit_of_ne_zero (hnz1 (w1, m1) List.mem_cons_self)
      obtain ⟨_, hm2, _⟩ := (hiff w1 b).1 ⟨m1, List.mem_cons_self, hb⟩
      cases hm2
  | (w1, m1) :: r1, (w2, m2) :: r2, hpw1, hpw2, hnz1, hnz2, hiff => by
      have hpw1_c := List.pairwise_cons.1 hpw1
      have hpw2_c := List.pairwise_cons.1 hpw2
      have hw_eq : w1 = w2 := by
        rcases Nat.lt_trichotomy w1 w2 with hlt | rfl | hgt
        · obtain ⟨b, hb⟩ := exists_testBit_of_ne_zero (hnz1 (w1, m1) List.mem_cons_self)
          obtain ⟨m', hm', _⟩ := (hiff w1 b).1 ⟨m1, List.mem_cons_self, hb⟩
          rcases List.mem_cons.1 hm' with heq | htl
          · have := (Prod.mk.inj heq).1; omega
          · have := hpw2_c.1 (w1, m') htl; omega
        · rfl
        · obtain ⟨b, hb⟩ := exists_testBit_of_ne_zero (hnz2 (w2, m2) List.mem_cons_self)
          obtain ⟨m', hm', _⟩ := (hiff w2 b).2 ⟨m2, List.mem_cons_self, hb⟩
          rcases List.mem_cons.1 hm' with heq | htl
          · have := (Prod.mk.inj heq).1; omega
          · have := hpw1_c.1 (w2, m') htl; omega
      subst hw_eq
      have hm_eq : m1 = m2 := by
        apply Nat.eq_of_testBit_eq
        intro b
        apply Bool.eq_iff_iff.2
        constructor <;> intro hb
        · obtain ⟨m', hm', hb'⟩ := (hiff w1 b).1 ⟨m1, List.mem_cons_self, hb⟩
          rw [pairwise_key_unique hpw2 List.mem_cons_self hm']; exact hb'
        · obtain ⟨m', hm', hb'⟩ := (hiff w1 b).2 ⟨m2, List.mem_cons_self, hb⟩
          rw [pairwise_key_unique hpw1 List.mem_cons_self hm']; exact hb'
      subst hm_eq
      congr 1
      refine sorted_nonzero_tbl_ext r1 r2 hpw1_c.2 hpw2_c.2
        (fun p hp => hnz1 p (List.mem_cons_of_mem _ hp))
        (fun p hp => hnz2 p (List.mem_cons_of_mem _ hp)) ?_
      intro w b
      constructor <;> rintro ⟨m, hm, hb⟩
      · have hgt : w1 < w := hpw1_c.1 (w, m) hm
        obtain ⟨m', hm', hb'⟩ := (hiff w b).1 ⟨m, List.mem_cons_of_mem _ hm, hb⟩
        rcases List.mem_cons.1 hm' with heq | htl
        · have := (Prod.mk.inj heq).1; omega
        · exact ⟨m', htl, hb'⟩
      · have hgt : w1 < w := hpw2_c.1 (w, m) hm
        obtain ⟨m', hm', hb'⟩ := (hiff w b).2 ⟨m, List.mem_cons_of_mem _ hm, hb⟩
        rcases List.mem_cons.1 hm' with heq | htl
        · have := (Prod.mk.inj heq).1; omega
        · exact ⟨m', htl, hb'⟩

private theorem testBit_lor_eq (a b i : Nat) :
    (Nat.lor a b).testBit i = (a.testBit i || b.testBit i) :=
  Nat.testBit_or a b i

private theorem lor_shift_eq_add {q d : Nat} :
    Nat.lor (q * 2 ^ (d + 1)) (1 <<< d) = q * 2 ^ (d + 1) + 2 ^ d := by
  apply Nat.eq_of_testBit_eq
  intro i
  rw [testBit_lor_eq, Nat.one_shiftLeft]
  have hmul : q * 2 ^ (d + 1) = 2 ^ d * (2 * q) := by rw [Nat.pow_succ]; ring
  rw [hmul]
  rcases Nat.lt_trichotomy i d with hlt | rfl | hgt
  · have h1 : (2 ^ d * (2 * q)).testBit i = false := by
      rw [Nat.mul_comm, Nat.testBit_mul_two_pow]; simp [Nat.not_le.2 hlt]
    have h2 : (2 ^ d).testBit i = false := by
      rw [Nat.testBit_two_pow]; simp [Nat.ne_of_gt hlt]
    have h3 : (2 ^ d * (2 * q) + 2 ^ d).testBit i = false := by
      have : 2 ^ d * (2 * q) + 2 ^ d = (2 * q + 1) * 2 ^ d := by ring
      rw [this, Nat.testBit_mul_two_pow]; simp [Nat.not_le.2 hlt]
    rw [h1, h2, h3]; rfl
  · have h2 : (2 ^ i).testBit i = true := by rw [Nat.testBit_two_pow]; simp
    have h3 : (2 ^ i * (2 * q) + 2 ^ i).testBit i = true := by
      have : 2 ^ i * (2 * q) + 2 ^ i = (2 * q + 1) * 2 ^ i := by ring
      rw [this, Nat.testBit_mul_two_pow]; simp [Nat.testBit_zero]
    rw [h2, h3, Bool.or_true]
  · have h2 : (2 ^ d).testBit i = false := by
      rw [Nat.testBit_two_pow]; simp [Nat.ne_of_lt hgt]
    have h1 : (2 ^ d * (2 * q)).testBit i = (2 * q).testBit (i - d) := by
      rw [Nat.mul_comm, Nat.testBit_mul_two_pow]; simp [Nat.le_of_lt hgt]
    have h3 : (2 ^ d * (2 * q) + 2 ^ d).testBit i = (2 * q + 1).testBit (i - d) := by
      have : 2 ^ d * (2 * q) + 2 ^ d = (2 * q + 1) * 2 ^ d := by ring
      rw [this, Nat.testBit_mul_two_pow]; simp [Nat.le_of_lt hgt]
    obtain ⟨m, hm⟩ : ∃ m, i - d = m + 1 := ⟨i - d - 1, by omega⟩
    rw [h2, Bool.or_false, h1, h3, hm, Nat.testBit_succ, Nat.testBit_succ]
    have hdiv : (2 * q + 1) / 2 = q ∧ (2 * q) / 2 = q := by omega
    rw [hdiv.1, hdiv.2]

private theorem testBit_in_block {q d k : Nat}
    (hlo : q * 2 ^ (d + 1) ≤ k) (hhi : k < q * 2 ^ (d + 1) + 2 ^ (d + 1)) :
    k.testBit d = decide (q * 2 ^ (d + 1) + 2 ^ d ≤ k) := by
  have hp : 2 ^ (d + 1) = 2 * 2 ^ d := by rw [Nat.pow_succ]; ring
  have h2q : (2 * q) * 2 ^ d = q * 2 ^ (d + 1) := by rw [hp]; ring
  rw [Nat.testBit, Nat.shiftRight_eq_div_pow]
  by_cases hmid : q * 2 ^ (d + 1) + 2 ^ d ≤ k
  · have hdiv : k / 2 ^ d = 2 * q + 1 := by
      apply Nat.div_eq_of_lt_le
      · calc (2 * q + 1) * 2 ^ d = q * 2 ^ (d + 1) + 2 ^ d := by rw [hp]; ring
          _ ≤ k := hmid
      · calc k < q * 2 ^ (d + 1) + 2 ^ (d + 1) := hhi
          _ = (2 * q + 1 + 1) * 2 ^ d := by rw [hp]; ring
    rw [decide_eq_true hmid, hdiv]; simp
  · have hdiv : k / 2 ^ d = 2 * q := by
      apply Nat.div_eq_of_lt_le
      · rw [h2q]; exact hlo
      · calc k < q * 2 ^ (d + 1) + 2 ^ d := by omega
          _ = (2 * q + 1) * 2 ^ d := by rw [hp]; ring
    rw [decide_eq_false hmid, hdiv]; simp

def ArcTrieInv : Nat → Nat → ArcTrie → (Nat → Nat → Prop) → Prop
  | 0, _, .empty, S => ∀ k b, ¬ S k b
  | 0, pfx, .leaf m, S => m ≠ 0 ∧ ∀ k b, S k b ↔ (k = pfx ∧ m.testBit b = true)
  | 0, _, .branch _ _, _ => False
  | _ + 1, _, .empty, S => ∀ k b, ¬ S k b
  | _ + 1, _, .leaf _, _ => False
  | d + 1, q, .branch l r, S =>
      (∀ k b, S k b → q * 2 ^ (d + 1) ≤ k ∧ k < q * 2 ^ (d + 1) + 2 ^ (d + 1)) ∧
      ArcTrieInv d (2 * q) l (fun k b => S k b ∧ k < q * 2 ^ (d + 1) + 2 ^ d) ∧
      ArcTrieInv d (2 * q + 1) r (fun k b => S k b ∧ q * 2 ^ (d + 1) + 2 ^ d ≤ k)

theorem ArcTrieInv_congr :
    ∀ {d q : Nat} {tr : ArcTrie} {S1 S2 : Nat → Nat → Prop},
      (∀ k b, S1 k b ↔ S2 k b) → ArcTrieInv d q tr S1 → ArcTrieInv d q tr S2
  | 0, _, .empty, _, _, heq, h => fun k b h2 => h k b ((heq k b).2 h2)
  | 0, _, .leaf _, _, _, heq, ⟨hm, hiff⟩ => ⟨hm, fun k b => (heq k b).symm.trans (hiff k b)⟩
  | 0, _, .branch _ _, _, _, _, h => False.elim h
  | _ + 1, _, .empty, _, _, heq, h => fun k b h2 => h k b ((heq k b).2 h2)
  | _ + 1, _, .leaf _, _, _, _, h => False.elim h
  | _ + 1, _, .branch _ _, _, _, heq, ⟨hbnd, hL, hR⟩ =>
      ⟨fun k b h2 => hbnd k b ((heq k b).2 h2),
       ArcTrieInv_congr (fun k b => and_congr_left' (heq k b)) hL,
       ArcTrieInv_congr (fun k b => and_congr_left' (heq k b)) hR⟩

private theorem one_shl_ne_zero (b0 : Nat) : (1 <<< b0) ≠ 0 := by
  rw [Nat.one_shiftLeft]; positivity

private theorem lor_one_shl_ne_zero (m b0 : Nat) : Nat.lor m (1 <<< b0) ≠ 0 := by
  intro h0
  have hb : (Nat.lor m (1 <<< b0)).testBit b0 = true := by
    rw [testBit_lor_eq, Nat.one_shiftLeft, Nat.testBit_two_pow]; simp
  rw [h0] at hb; simp at hb

theorem arcTrieOr_inv :
    ∀ (d q : Nat) (tr : ArcTrie) (S : Nat → Nat → Prop) (key b0 : Nat),
      ArcTrieInv d q tr S →
      q * 2 ^ d ≤ key → key < q * 2 ^ d + 2 ^ d →
      ArcTrieInv d q (arcTrieOr d tr key (1 <<< b0)) (fun k b => S k b ∨ (k = key ∧ b = b0))
  | 0, q, .empty, S, key, b0, hInv, hlo, hhi => by
      have hk : key = q := by simp at hlo hhi; omega
      subst hk
      refine ⟨one_shl_ne_zero b0, fun k b => ?_⟩
      rw [Nat.one_shiftLeft, Nat.testBit_two_pow]
      constructor
      · rintro (hs | ⟨rfl, rfl⟩)
        · exact False.elim (hInv k b hs)
        · simp
      · rintro ⟨rfl, hb⟩
        simp at hb; exact Or.inr ⟨rfl, hb.symm⟩
  | 0, q, .leaf m, S, key, b0, ⟨_, hiff⟩, hlo, hhi => by
      have hk : key = q := by simp at hlo hhi; omega
      subst hk
      refine ⟨lor_one_shl_ne_zero m b0, fun k b => ?_⟩
      rw [testBit_lor_eq, Bool.or_eq_true, Nat.one_shiftLeft, Nat.testBit_two_pow]
      constructor
      · rintro (hs | ⟨rfl, rfl⟩)
        · obtain ⟨rfl, hb⟩ := (hiff k b).1 hs
          exact ⟨rfl, Or.inl hb⟩
        · exact ⟨rfl, Or.inr (by simp)⟩
      · rintro ⟨rfl, hb | hb⟩
        · exact Or.inl ((hiff k b).2 ⟨rfl, hb⟩)
        · simp at hb; exact Or.inr ⟨rfl, hb.symm⟩
  | 0, _, .branch _ _, _, _, _, hInv, _, _ => False.elim hInv
  | d + 1, q, .empty, S, key, b0, hInv, hlo, hhi => by
      unfold arcTrieOr
      rw [testBit_in_block hlo hhi]
      have hp : 2 ^ (d + 1) = 2 * 2 ^ d := by rw [Nat.pow_succ]; ring
      have h2q : (2 * q) * 2 ^ d = q * 2 ^ (d + 1) := by rw [hp]; ring
      have h2q1 : (2 * q + 1) * 2 ^ d = q * 2 ^ (d + 1) + 2 ^ d := by rw [hp]; ring
      have hemptyL : ArcTrieInv d (2 * q) .empty (fun k b => S k b ∧ k < q * 2 ^ (d + 1) + 2 ^ d) := by
        cases d <;> exact fun k b h => hInv k b h.1
      have hemptyR : ArcTrieInv d (2 * q + 1) .empty (fun k b => S k b ∧ q * 2 ^ (d + 1) + 2 ^ d ≤ k) := by
        cases d <;> exact fun k b h => hInv k b h.1
      by_cases hmid : q * 2 ^ (d + 1) + 2 ^ d ≤ key
      · rw [decide_eq_true hmid]; simp only [↓reduceIte]
        refine ⟨?_, ?_, ?_⟩
        · rintro k b (hs | ⟨rfl, _⟩)
          · exact False.elim (hInv k b hs)
          · exact ⟨hlo, hhi⟩
        · refine ArcTrieInv_congr (fun k b => ?_) hemptyL
          constructor
          · rintro ⟨hs, hlt⟩; exact ⟨Or.inl hs, hlt⟩
          · rintro ⟨hs | ⟨rfl, _⟩, hlt⟩
            · exact ⟨hs, hlt⟩
            · omega
        · refine ArcTrieInv_congr (fun k b => ?_)
            (arcTrieOr_inv d (2 * q + 1) .empty _ key b0 hemptyR (by omega) (by omega))
          constructor
          · rintro (⟨hs, hge⟩ | ⟨rfl, rfl⟩)
            · exact ⟨Or.inl hs, hge⟩
            · exact ⟨Or.inr ⟨rfl, rfl⟩, hmid⟩
          · rintro ⟨hs | ⟨rfl, rfl⟩, hge⟩
            · exact Or.inl ⟨hs, hge⟩
            · exact Or.inr ⟨rfl, rfl⟩
      · rw [decide_eq_false hmid]; simp only [Bool.false_eq_true, ↓reduceIte]
        have hlt_key : key < q * 2 ^ (d + 1) + 2 ^ d := by omega
        refine ⟨?_, ?_, ?_⟩
        · rintro k b (hs | ⟨rfl, _⟩)
          · exact False.elim (hInv k b hs)
          · exact ⟨hlo, hhi⟩
        · refine ArcTrieInv_congr (fun k b => ?_)
            (arcTrieOr_inv d (2 * q) .empty _ key b0 hemptyL (by omega) (by omega))
          constructor
          · rintro (⟨hs, hlt⟩ | ⟨rfl, rfl⟩)
            · exact ⟨Or.inl hs, hlt⟩
            · exact ⟨Or.inr ⟨rfl, rfl⟩, hlt_key⟩
          · rintro ⟨hs | ⟨rfl, rfl⟩, hlt⟩
            · exact Or.inl ⟨hs, hlt⟩
            · exact Or.inr ⟨rfl, rfl⟩
        · refine ArcTrieInv_congr (fun k b => ?_) hemptyR
          constructor
          · rintro ⟨hs, hge⟩; exact ⟨Or.inl hs, hge⟩
          · rintro ⟨hs | ⟨rfl, _⟩, hge⟩
            · exact ⟨hs, hge⟩
            · omega
  | _ + 1, _, .leaf _, _, _, _, hInv, _, _ => False.elim hInv
  | d + 1, q, .branch l r, S, key, b0, ⟨hbnd, hL, hR⟩, hlo, hhi => by
      unfold arcTrieOr
      rw [testBit_in_block hlo hhi]
      have hp : 2 ^ (d + 1) = 2 * 2 ^ d := by rw [Nat.pow_succ]; ring
      have h2q : (2 * q) * 2 ^ d = q * 2 ^ (d + 1) := by rw [hp]; ring
      have h2q1 : (2 * q + 1) * 2 ^ d = q * 2 ^ (d + 1) + 2 ^ d := by rw [hp]; ring
      by_cases hmid : q * 2 ^ (d + 1) + 2 ^ d ≤ key
      · rw [decide_eq_true hmid]; simp only [↓reduceIte]
        refine ⟨?_, ?_, ?_⟩
        · rintro k b (hs | ⟨rfl, _⟩)
          · exact hbnd k b hs
          · exact ⟨hlo, hhi⟩
        · refine ArcTrieInv_congr (fun k b => ?_) hL
          constructor
          · rintro ⟨hs, hlt⟩; exact ⟨Or.inl hs, hlt⟩
          · rintro ⟨hs | ⟨rfl, _⟩, hlt⟩
            · exact ⟨hs, hlt⟩
            · omega
        · refine ArcTrieInv_congr (fun k b => ?_)
            (arcTrieOr_inv d (2 * q + 1) r _ key b0 hR (by omega) (by omega))
          constructor
          · rintro (⟨hs, hge⟩ | ⟨rfl, rfl⟩)
            · exact ⟨Or.inl hs, hge⟩
            · exact ⟨Or.inr ⟨rfl, rfl⟩, hmid⟩
          · rintro ⟨hs | ⟨rfl, rfl⟩, hge⟩
            · exact Or.inl ⟨hs, hge⟩
            · exact Or.inr ⟨rfl, rfl⟩
      · rw [decide_eq_false hmid]; simp only [Bool.false_eq_true, ↓reduceIte]
        have hlt_key : key < q * 2 ^ (d + 1) + 2 ^ d := by omega
        refine ⟨?_, ?_, ?_⟩
        · rintro k b (hs | ⟨rfl, _⟩)
          · exact hbnd k b hs
          · exact ⟨hlo, hhi⟩
        · refine ArcTrieInv_congr (fun k b => ?_)
            (arcTrieOr_inv d (2 * q) l _ key b0 hL (by omega) (by omega))
          constructor
          · rintro (⟨hs, hlt⟩ | ⟨rfl, rfl⟩)
            · exact ⟨Or.inl hs, hlt⟩
            · exact ⟨Or.inr ⟨rfl, rfl⟩, hlt_key⟩
          · rintro ⟨hs | ⟨rfl, rfl⟩, hlt⟩
            · exact Or.inl ⟨hs, hlt⟩
            · exact Or.inr ⟨rfl, rfl⟩
        · refine ArcTrieInv_congr (fun k b => ?_) hR
          constructor
          · rintro ⟨hs, hge⟩; exact ⟨Or.inl hs, hge⟩
          · rintro ⟨hs | ⟨rfl, _⟩, hge⟩
            · exact ⟨hs, hge⟩
            · omega

theorem arcTrieToList_spec :
    ∀ (d q : Nat) (tr : ArcTrie) (S : Nat → Nat → Prop) (acc : List (Nat × Nat)),
      ArcTrieInv d q tr S →
      List.Pairwise (fun a b => a.1 < b.1) acc →
      (∀ p ∈ acc, q * 2 ^ d + 2 ^ d ≤ p.1 ∧ p.2 ≠ 0) →
      let out := arcTrieToList d (q * 2 ^ d) tr acc
      List.Pairwise (fun a b => a.1 < b.1) out ∧
      (∀ p ∈ out, q * 2 ^ d ≤ p.1 ∧ p.2 ≠ 0) ∧
      (∀ w b, (∃ m, (w, m) ∈ out ∧ m.testBit b = true) ↔
        (S w b ∨ ∃ m, (w, m) ∈ acc ∧ m.testBit b = true))
  | 0, q, .empty, S, acc, hInv, hpw, hacc => by
      dsimp only [arcTrieToList]
      refine ⟨hpw, fun p hp => ⟨Nat.le_trans (Nat.le_add_right _ _) (hacc p hp).1, (hacc p hp).2⟩,
        fun w b => ?_⟩
      constructor
      · intro h; exact Or.inr h
      · rintro (hs | h)
        · exact False.elim (hInv w b hs)
        · exact h
  | 0, q, .leaf m, S, acc, ⟨hm_nz, hiff⟩, hpw, hacc => by
      simp only [Nat.pow_zero, Nat.mul_one, arcTrieToList]
      refine ⟨List.pairwise_cons.2 ⟨fun p hp => by have := (hacc p hp).1; simp at this; omega, hpw⟩,
        fun p hp => ?_, fun w b => ?_⟩
      · rcases List.mem_cons.1 hp with rfl | htl
        · exact ⟨Nat.le_refl _, hm_nz⟩
        · exact ⟨by have := (hacc p htl).1; simp at this; omega, (hacc p htl).2⟩
      · constructor
        · rintro ⟨m', hm', hb⟩
          rcases List.mem_cons.1 hm' with heq | htl
          · rcases Prod.mk.inj heq with ⟨rfl, rfl⟩
            exact Or.inl ((hiff w b).2 ⟨rfl, hb⟩)
          · exact Or.inr ⟨m', htl, hb⟩
        · rintro (hs | ⟨m', htl, hb⟩)
          · obtain ⟨rfl, hb⟩ := (hiff w b).1 hs
            exact ⟨m, List.mem_cons_self, hb⟩
          · exact ⟨m', List.mem_cons_of_mem _ htl, hb⟩
  | 0, _, .branch _ _, _, _, hInv, _, _ => False.elim hInv
  | _ + 1, q, .empty, S, acc, hInv, hpw, hacc => by
      dsimp only [arcTrieToList]
      refine ⟨hpw, fun p hp => ⟨Nat.le_trans (Nat.le_add_right _ _) (hacc p hp).1, (hacc p hp).2⟩,
        fun w b => ?_⟩
      constructor
      · intro h; exact Or.inr h
      · rintro (hs | h)
        · exact False.elim (hInv w b hs)
        · exact h
  | _ + 1, _, .leaf _, _, _, hInv, _, _ => False.elim hInv
  | d + 1, q, .branch l r, S, acc, ⟨hbnd, hL, hR⟩, hpw, hacc => by
      dsimp only [arcTrieToList]
      have hp : 2 ^ (d + 1) = 2 * 2 ^ d := by rw [Nat.pow_succ]; ring
      have h2q : (2 * q) * 2 ^ d = q * 2 ^ (d + 1) := by rw [hp]; ring
      have h2q1 : (2 * q + 1) * 2 ^ d = q * 2 ^ (d + 1) + 2 ^ d := by rw [hp]; ring
      rw [lor_shift_eq_add, ← h2q1]
      have haccR : ∀ p ∈ acc, (2 * q + 1) * 2 ^ d + 2 ^ d ≤ p.1 ∧ p.2 ≠ 0 := by
        intro p hp_mem
        refine ⟨?_, (hacc p hp_mem).2⟩
        have := (hacc p hp_mem).1; omega
      obtain ⟨hpwR, hbndR, hiffR⟩ := arcTrieToList_spec d (2 * q + 1) r _ acc hR hpw haccR
      rw [← h2q]
      have haccL : ∀ p ∈ arcTrieToList d ((2 * q + 1) * 2 ^ d) r acc,
          (2 * q) * 2 ^ d + 2 ^ d ≤ p.1 ∧ p.2 ≠ 0 := by
        intro p hp_mem
        refine ⟨?_, (hbndR p hp_mem).2⟩
        have := (hbndR p hp_mem).1; omega
      obtain ⟨hpwL, hbndL, hiffL⟩ := arcTrieToList_spec d (2 * q) l _ _ hL hpwR haccL
      refine ⟨hpwL, fun p hp_mem => ⟨(hbndL p hp_mem).1, (hbndL p hp_mem).2⟩, fun w b => ?_⟩
      rw [hiffL w b, hiffR w b]
      constructor
      · rintro (⟨hs, _⟩ | ⟨hs, _⟩ | h)
        · exact Or.inl hs
        · exact Or.inl hs
        · exact Or.inr h
      · rintro (hs | h)
        · have hw := hbnd w b hs
          by_cases hmid : q * 2 ^ (d + 1) + 2 ^ d ≤ w
          · exact Or.inr (Or.inl ⟨hs, hmid⟩)
          · exact Or.inl ⟨hs, by omega⟩
        · exact Or.inr (Or.inr h)

/-! ### 2. `FTrie4` Deduplication & `evalFast4` ↔ `evalK3ProgCanonFast` -/

def ftMem : FTrie4 → List KCol4 → Bool
  | .empty, _ => false
  | .node h _ _ _ _, [] => h
  | .node _ c0 c1 c2 c3, c :: cs =>
      match c with
      | .c0 => ftMem c0 cs
      | .c1 => ftMem c1 cs
      | .c2 => ftMem c2 cs
      | .c3 => ftMem c3 cs

def dropAtC : Nat → List KCol4 → List KCol4
  | _, [] => []
  | 0, _ :: cs => cs
  | k + 1, c :: cs => c :: dropAtC k cs

theorem dropAtC_of_ge : ∀ (k : Nat) (xs : List KCol4), xs.length ≤ k → dropAtC k xs = xs
  | 0, [], _ => rfl
  | _ + 1, [], _ => rfl
  | 0, _ :: _, h => by simp at h
  | k + 1, c :: cs, h => by
      simp only [dropAtC]
      rw [dropAtC_of_ge k cs (by simp at h; omega)]

theorem ftMem_ftInsSkip :
    ∀ (xs : List KCol4) (k : Nat) (tr : FTrie4) (ys : List KCol4),
      xs.length ≤ 999999 →
      ftMem (ftInsSkip k tr xs) ys = (ftMem tr ys || decide (ys = dropAtC k xs))
  | [], 0, .empty, ys, _ => by
      cases ys with
      | nil => rfl
      | cons y _ => cases y <;> rfl
  | [], _ + 1, .empty, ys, _ => by
      cases ys with
      | nil => rfl
      | cons y _ => cases y <;> rfl
  | [], 0, .node _ c0 c1 c2 c3, ys, _ => by
      cases ys with
      | nil => simp [ftInsSkip, dropAtC, ftMem]
      | cons y _ => cases y <;> simp [ftInsSkip, dropAtC, ftMem]
  | [], _ + 1, .node _ c0 c1 c2 c3, ys, _ => by
      cases ys with
      | nil => simp [ftInsSkip, dropAtC, ftMem]
      | cons y _ => cases y <;> simp [ftInsSkip, dropAtC, ftMem]
  | c :: cs, 0, .empty, ys, hlen => by
      have hcs : cs.length ≤ 999999 := by simp at hlen; omega
      simp only [ftInsSkip, dropAtC]
      rw [ftMem_ftInsSkip cs 999999 .empty ys hcs, dropAtC_of_ge 999999 cs hcs]; rfl
  | c :: cs, 0, .node h c0 c1 c2 c3, ys, hlen => by
      have hcs : cs.length ≤ 999999 := by simp at hlen; omega
      simp only [ftInsSkip, dropAtC]
      rw [ftMem_ftInsSkip cs 999999 _ ys hcs, dropAtC_of_ge 999999 cs hcs]; rfl
  | c :: cs, k + 1, .empty, ys, hlen => by
      have hcs : cs.length ≤ 999999 := by simp at hlen; omega
      simp only [ftInsSkip, dropAtC]
      cases c <;> (
        cases ys with
        | nil => simp [ftMem]
        | cons y yr =>
            cases y <;> simp [ftMem, ftMem_ftInsSkip cs k .empty yr hcs])
  | c :: cs, k + 1, .node h c0 c1 c2 c3, ys, hlen => by
      have hcs : cs.length ≤ 999999 := by simp at hlen; omega
      simp only [ftInsSkip, dropAtC]
      cases c <;> (
        cases ys with
        | nil => simp [ftMem]
        | cons y yr =>
            cases y <;> simp [ftMem, ftMem_ftInsSkip cs k _ yr hcs])

theorem revStrict_eq : ∀ (xs acc : List KCol4), revStrict xs acc = xs.reverse ++ acc
  | [], acc => rfl
  | .c0 :: cs, acc => by simp [revStrict, revStrict_eq cs]
  | .c1 :: cs, acc => by simp [revStrict, revStrict_eq cs]
  | .c2 :: cs, acc => by simp [revStrict, revStrict_eq cs]
  | .c3 :: cs, acc => by simp [revStrict, revStrict_eq cs]

theorem mem_ftToListAux :
    ∀ (tr : FTrie4) (revPfx : List KCol4) (acc : List (List KCol4)) (ys : List KCol4),
      ys ∈ ftToListAux tr revPfx acc ↔
        (∃ sfx, ftMem tr sfx = true ∧ ys = revPfx.reverse ++ sfx) ∨ ys ∈ acc
  | .empty, _, acc, ys => by simp [ftToListAux, ftMem]
  | .node h c0 c1 c2 c3, revPfx, acc, ys => by
      simp only [ftToListAux, mem_ftToListAux c0, mem_ftToListAux c1,
        mem_ftToListAux c2, mem_ftToListAux c3, revStrict_eq, List.append_nil]
      have hbase : ys ∈ (if h = true then revPfx.reverse :: acc else acc) ↔
          (ftMem (.node h c0 c1 c2 c3) [] = true ∧ ys = revPfx.reverse ++ []) ∨ ys ∈ acc := by
        cases h <;> simp [ftMem]
      rw [hbase]
      constructor
      · rintro (⟨sfx, hm, rfl⟩ | ⟨sfx, hm, rfl⟩ | ⟨sfx, hm, rfl⟩ | ⟨sfx, hm, rfl⟩ | ⟨hm, rfl⟩ | hacc)
        · left; exact ⟨.c0 :: sfx, hm, by simp⟩
        · left; exact ⟨.c1 :: sfx, hm, by simp⟩
        · left; exact ⟨.c2 :: sfx, hm, by simp⟩
        · left; exact ⟨.c3 :: sfx, hm, by simp⟩
        · left; exact ⟨[], hm, by simp⟩
        · right; exact hacc
      · rintro (⟨sfx, hm, rfl⟩ | hacc)
        · cases sfx with
          | nil => right; right; right; right; left; exact ⟨hm, rfl⟩
          | cons c cs =>
              cases c with
              | c0 => left; exact ⟨cs, hm, by simp⟩
              | c1 => right; left; exact ⟨cs, hm, by simp⟩
              | c2 => right; right; left; exact ⟨cs, hm, by simp⟩
              | c3 => right; right; right; left; exact ⟨cs, hm, by simp⟩
        · right; right; right; right; right; exact hacc

theorem ftMem_forgetInsertAll :
    ∀ (sts : List (List KCol4)) (ih : Nat) (tr : FTrie4) (ys : List KCol4),
      (∀ st ∈ sts, st.length ≤ 999999) →
      (ftMem (forgetInsertAll ih sts tr) ys = true ↔
        ftMem tr ys = true ∨ ∃ st ∈ sts, ys = dropAtC ih st)
  | [], _, tr, ys, _ => by simp [forgetInsertAll]
  | st :: rest, ih, tr, ys, hlen => by
      simp only [forgetInsertAll]
      rw [ftMem_forgetInsertAll rest ih _ ys (fun s hs => hlen s (List.mem_cons_of_mem _ hs)),
          ftMem_ftInsSkip st ih tr ys (hlen st List.mem_cons_self),
          Bool.or_eq_true, decide_eq_true_eq]
      constructor
      · rintro ((htr | rfl) | ⟨s, hs, rfl⟩)
        · exact Or.inl htr
        · exact Or.inr ⟨st, List.mem_cons_self, rfl⟩
        · exact Or.inr ⟨s, List.mem_cons_of_mem _ hs, rfl⟩
      · rintro (htr | ⟨s, hs, rfl⟩)
        · exact Or.inl (Or.inl htr)
        · rcases List.mem_cons.1 hs with rfl | hr
          · exact Or.inl (Or.inr rfl)
          · exact Or.inr ⟨s, hr, rfl⟩

/-! ### 3. `progVarsLive` & `evalFast4` Exact State Equivalence -/

def progVarsLive : K3Prog → Option (List Nat)
  | .seedK3 u v w =>
      if !Nat.beq u v && !Nat.beq v w && !Nat.beq u w then some [w, v, u] else none
  | .glueK3 p a b w =>
      match progVarsLive p with
      | none => none
      | some vs =>
          if vs.contains a && vs.contains b && Nat.blt vs.length 900000 then
            some (if vs.contains w then vs else w :: vs)
          else none
  | .forgetVertex p h =>
      match progVarsLive p with
      | none => none
      | some vs => some (vs.filter (· != h))

def toFS (vars : List Nat) (st : List KCol4) : FrontierState :=
  List.zipWith (fun v c => (v, kcolToFin c)) vars st

theorem findVarIdx_none_iff :
    ∀ (vs : List Nat) (u base : Nat), findVarIdx vs u base = none ↔ u ∉ vs
  | [], _, _ => by simp [findVarIdx]
  | v :: vs, u, base => by
      unfold findVarIdx
      by_cases h : Nat.beq v u = true
      · rw [ite_eq_left h]
        have hv : v = u := Nat.eq_of_beq_eq_true h
        subst hv; simp
      · rw [ite_eq_right h, findVarIdx_none_iff vs u (base + 1)]
        have hne : u ≠ v := by
          intro he; subst he
          exact h (Nat.beq_refl u)
        simp [hne]

theorem findVarIdx_some_spec :
    ∀ (vs : List Nat) (u base idx : Nat),
      vs.Nodup →
      findVarIdx vs u base = some idx →
      ∃ k, ∃ (hk : k < vs.length), idx = base + k ∧ vs[k]'hk = u
  | [], _, _, _, _, h => nomatch h
  | v :: vs, u, base, idx, hnd, h => by
      rw [List.nodup_cons] at hnd
      unfold findVarIdx at h
      by_cases hb : Nat.beq v u = true
      · rw [ite_eq_left hb, Option.some.injEq] at h
        have hv : v = u := Nat.eq_of_beq_eq_true hb
        exact ⟨0, by simp, by omega, hv⟩
      · rw [ite_eq_right hb] at h
        obtain ⟨k', hk', hidx, hget⟩ := findVarIdx_some_spec vs u (base + 1) idx hnd.2 h
        exact ⟨k' + 1, by simp; omega, by omega, hget⟩

theorem lookupCol_toFS_of_get :
    ∀ (vs : List Nat) (st : List KCol4) (k : Nat) (hk : k < vs.length),
      vs.Nodup → st.length = vs.length →
      lookupCol (toFS vs st) (vs[k]'hk) = some (kcolToFin (getAtC st k))
  | [], _, _, hk, _, _ => nomatch hk
  | v :: vs, [], _, _, _, hlen => by simp at hlen
  | v :: vs, c :: cs, 0, _, _, _ => by
      simp [toFS, lookupCol, getAtC]
  | v :: vs, c :: cs, k + 1, hk, hnd, hlen => by
      rw [List.nodup_cons] at hnd
      have hk' : k < vs.length := by simp at hk; omega
      have hne : (v == vs[k]'hk') = false := by
        apply beq_false_of_ne
        intro heq; subst heq; exact hnd.1 (List.getElem_mem hk')
      simp only [toFS, List.zipWith_cons_cons, List.getElem_cons_succ, lookupCol, hne,
        Bool.false_eq_true, ↓reduceIte, getAtC]
      exact lookupCol_toFS_of_get vs cs k hk' hnd.2 (by simp at hlen; omega)

theorem lookupCol_toFS_of_not_mem :
    ∀ (vs : List Nat) (st : List KCol4) (u : Nat),
      u ∉ vs → lookupCol (toFS vs st) u = none
  | [], _, _, _ => rfl
  | _ :: _, [], _, _ => rfl
  | v :: vs, c :: cs, u, hnot => by
      simp only [List.mem_cons, not_or] at hnot
      have hne : (v == u) = false := beq_false_of_ne (Ne.symm hnot.1)
      simp only [toFS, List.zipWith_cons_cons, lookupCol, hne, Bool.false_eq_true, ↓reduceIte]
      exact lookupCol_toFS_of_not_mem vs cs u hnot.2

theorem dropAtVar_eq_filter :
    ∀ (vs : List Nat) (k : Nat) (hk : k < vs.length),
      vs.Nodup → dropAtVar k vs = vs.filter (· != vs[k]'hk)
  | [], _, hk, _ => nomatch hk
  | v :: vs, 0, _, hnd => by
      rw [List.nodup_cons] at hnd
      simp only [dropAtVar, List.getElem_cons_zero, List.filter_cons, bne_self_eq_false,
        Bool.false_eq_true, ↓reduceIte]
      symm
      apply List.filter_eq_self.2
      intro x hx
      exact bne_iff_ne.2 (fun he => hnd.1 (he ▸ hx))
  | v :: vs, k + 1, hk, hnd => by
      rw [List.nodup_cons] at hnd
      have hk' : k < vs.length := by simp at hk; omega
      have hne : (v != vs[k]'hk') = true :=
        bne_iff_ne.2 (fun he => hnd.1 (he ▸ List.getElem_mem hk'))
      simp only [dropAtVar, List.getElem_cons_succ, List.filter_cons, hne, ↓reduceIte]
      exact congrArg (v :: ·) (dropAtVar_eq_filter vs k hk' hnd.2)

theorem toFS_dropAt :
    ∀ (vs : List Nat) (st : List KCol4) (k : Nat) (hk : k < vs.length),
      vs.Nodup → st.length = vs.length →
      toFS (dropAtVar k vs) (dropAtC k st) = eraseVar (vs[k]'hk) (toFS vs st)
  | [], _, _, hk, _, _ => nomatch hk
  | _ :: _, [], _, _, _, hlen => by simp at hlen
  | v :: vs, c :: cs, 0, _, hnd, _ => by
      rw [List.nodup_cons] at hnd
      simp only [dropAtVar, dropAtC, List.getElem_cons_zero, eraseVar, toFS,
        List.zipWith_cons_cons, List.filter_cons, bne_self_eq_false, Bool.false_eq_true, ↓reduceIte]
      symm
      apply List.filter_eq_self.2
      intro p hp
      have hmem_fst : p.1 ∈ vs := by
        have h1 : p.1 ∈ (List.zipWith (fun x y => (x, kcolToFin y)) vs cs).map Prod.fst :=
          List.mem_map_of_mem hp
        have hmap : ∀ (xs : List Nat) (ys : List KCol4),
            (List.zipWith (fun x y => (x, kcolToFin y)) xs ys).map Prod.fst = xs.take ys.length := by
          intro xs
          induction xs with
          | nil => intro ys; simp
          | cons x xs' ih =>
              intro ys
              cases ys with
              | nil => simp
              | cons y ys' => simp [List.zipWith_cons_cons, ih ys']
        rw [hmap vs cs] at h1
        exact List.mem_of_mem_take h1
      exact bne_iff_ne.2 (fun he => hnd.1 (he ▸ hmem_fst))
  | v :: vs, c :: cs, k + 1, hk, hnd, hlen => by
      rw [List.nodup_cons] at hnd
      have hk' : k < vs.length := by simp at hk; omega
      have hne : (v != vs[k]'hk') = true :=
        bne_iff_ne.2 (fun he => hnd.1 (he ▸ List.getElem_mem hk'))
      simp only [dropAtVar, dropAtC, List.getElem_cons_succ, eraseVar, toFS,
        List.zipWith_cons_cons, List.filter_cons, hne, ↓reduceIte]
      exact congrArg ((v, kcolToFin c) :: ·)
        (toFS_dropAt vs cs k hk' hnd.2 (by simp at hlen; omega))

private def kcolList4 : List KCol4 := [.c0, .c1, .c2, .c3]

private theorem mem_kcolList4 (c : KCol4) : c ∈ kcolList4 := by cases c <;> decide

private theorem properTri_old_check :
    (kcolList4.all fun ca => kcolList4.all fun cb => kcolList4.all fun cw =>
      properTri (kcolToFin ca) (kcolToFin cb) (kcolToFin cw) ==
        (colNe ca cb && colNe ca cw && colNe cb cw)) = true := by decide

private theorem properTri_old_eq (ca cb cw : KCol4) :
    properTri (kcolToFin ca) (kcolToFin cb) (kcolToFin cw) =
      (colNe ca cb && colNe ca cw && colNe cb cw) := by
  have h := properTri_old_check
  simp only [List.all_eq_true, beq_iff_eq] at h
  exact h ca (mem_kcolList4 ca) cb (mem_kcolList4 cb) cw (mem_kcolList4 cw)

private theorem properTri_new_check :
    (kcolList4.all fun ca => kcolList4.all fun cb => SingleRuleK3.fin4List.all fun cw =>
      properTri (kcolToFin ca) (kcolToFin cb) cw ==
        match otherTwo ca cb with
        | none => false
        | some (d1, d2) => (cw == kcolToFin d1) || (cw == kcolToFin d2)) = true := by decide

private theorem properTri_new_iff (ca cb : KCol4) (cw : Color4) :
    properTri (kcolToFin ca) (kcolToFin cb) cw = true ↔
      ∃ d1 d2, otherTwo ca cb = some (d1, d2) ∧ (cw = kcolToFin d1 ∨ cw = kcolToFin d2) := by
  have h := properTri_new_check
  simp only [List.all_eq_true] at h
  have hrow := eq_of_beq (h ca (mem_kcolList4 ca) cb (mem_kcolList4 cb) cw (mem_fin4List cw))
  rw [hrow]
  cases hot : otherTwo ca cb with
  | none => simp
  | some p =>
      rcases p with ⟨d1, d2⟩
      simp [Bool.or_eq_true, beq_iff_eq]

theorem mem_glueOldW :
    ∀ (ia ib iw : Nat) (sts acc : List (List KCol4)) (y : List KCol4),
      y ∈ glueOldW ia ib iw sts acc ↔
        y ∈ acc ∨ (y ∈ sts ∧ (colNe (getAtC y ia) (getAtC y ib) &&
          colNe (getAtC y ia) (getAtC y iw) && colNe (getAtC y ib) (getAtC y iw)) = true)
  | _, _, _, [], acc, y => by simp [glueOldW]
  | ia, ib, iw, st :: rest, acc, y => by
      unfold glueOldW
      dsimp only
      by_cases hok : (colNe (getAtC st ia) (getAtC st ib) &&
          colNe (getAtC st ia) (getAtC st iw) && colNe (getAtC st ib) (getAtC st iw)) = true
      · rw [ite_eq_left hok, mem_glueOldW ia ib iw rest (st :: acc) y]
        simp only [List.mem_cons]
        constructor
        · rintro ((rfl | hacc) | ⟨hr, hy⟩)
          · exact Or.inr ⟨Or.inl rfl, hok⟩
          · exact Or.inl hacc
          · exact Or.inr ⟨Or.inr hr, hy⟩
        · rintro (hacc | ⟨rfl | hr, hy⟩)
          · exact Or.inl (Or.inr hacc)
          · exact Or.inl (Or.inl rfl)
          · exact Or.inr ⟨hr, hy⟩
      · rw [ite_eq_right hok, mem_glueOldW ia ib iw rest acc y]
        simp only [List.mem_cons]
        constructor
        · rintro (hacc | ⟨hr, hy⟩)
          · exact Or.inl hacc
          · exact Or.inr ⟨Or.inr hr, hy⟩
        · rintro (hacc | ⟨rfl | hr, hy⟩)
          · exact Or.inl hacc
          · exact absurd hy hok
          · exact Or.inr ⟨hr, hy⟩

theorem mem_glueNewW :
    ∀ (ia ib : Nat) (sts acc : List (List KCol4)) (y : List KCol4),
      y ∈ glueNewW ia ib sts acc ↔
        y ∈ acc ∨ ∃ st ∈ sts, ∃ d1 d2,
          otherTwo (getAtC st ia) (getAtC st ib) = some (d1, d2) ∧ (y = d1 :: st ∨ y = d2 :: st)
  | _, _, [], acc, y => by simp [glueNewW]
  | ia, ib, st :: rest, acc, y => by
      unfold glueNewW
      cases hot : otherTwo (getAtC st ia) (getAtC st ib) with
      | none =>
          rw [mem_glueNewW ia ib rest acc y]
          constructor
          · rintro (hacc | ⟨s, hs, d1, d2, h2, hy⟩)
            · exact Or.inl hacc
            · exact Or.inr ⟨s, List.mem_cons_of_mem _ hs, d1, d2, h2, hy⟩
          · rintro (hacc | ⟨s, hs, d1, d2, h2, hy⟩)
            · exact Or.inl hacc
            · rcases List.mem_cons.1 hs with rfl | hsr
              · rw [hot] at h2; cases h2
              · exact Or.inr ⟨s, hsr, d1, d2, h2, hy⟩
      | some p =>
          rcases p with ⟨d1, d2⟩
          rw [mem_glueNewW ia ib rest ((d2 :: st) :: (d1 :: st) :: acc) y]
          simp only [List.mem_cons]
          constructor
          · rintro ((rfl | rfl | hacc) | ⟨s, hs, e1, e2, h2, hy⟩)
            · exact Or.inr ⟨st, Or.inl rfl, d1, d2, hot, Or.inr rfl⟩
            · exact Or.inr ⟨st, Or.inl rfl, d1, d2, hot, Or.inl rfl⟩
            · exact Or.inl hacc
            · exact Or.inr ⟨s, Or.inr hs, e1, e2, h2, hy⟩
          · rintro (hacc | ⟨s, rfl | hs, e1, e2, h2, hy⟩)
            · exact Or.inl (Or.inr (Or.inr hacc))
            · rw [hot] at h2; rcases Option.some.inj h2 with ⟨rfl, rfl⟩
              rcases hy with rfl | rfl
              · exact Or.inl (Or.inr (Or.inl rfl))
              · exact Or.inl (Or.inl rfl)
            · exact Or.inr ⟨s, hs, e1, e2, h2, hy⟩

theorem evalFast4_spec :
    ∀ (p : K3Prog) (vs : List Nat),
      progVarsLive p = some vs →
      vs.Nodup ∧ vs.length ≤ 900000 ∧
      (evalFast4 p).1 = vs ∧
      (∀ st ∈ (evalFast4 p).2, st.length = vs.length) ∧
      (∀ fs : FrontierState, fs ∈ evalK3ProgCanonFast p ↔ ∃ st ∈ (evalFast4 p).2, toFS vs st = fs)
  | .seedK3 u v w, vs, hp => by
      unfold progVarsLive at hp
      by_cases hcond : (!Nat.beq u v && !Nat.beq v w && !Nat.beq u w) = true
      · rw [ite_eq_left hcond, Option.some.injEq] at hp
        subst hp
        have huv : u ≠ v := fun he => by subst he; simp at hcond
        have hvw : v ≠ w := fun he => by subst he; simp at hcond
        have huw : u ≠ w := fun he => by subst he; simp at hcond
        have hcond' : ((u != v) && (v != w) && (u != w)) = true := by simp [huv, hvw, huw]
        refine ⟨by simp [Ne.symm hvw, Ne.symm huw, Ne.symm huv], by simp, ?_, ?_, ?_⟩
        · simp [evalFast4, hcond]
        · intro st hst; simp [evalFast4, hcond] at hst; subst hst; rfl
        · intro fs
          simp only [evalK3ProgCanonFast, hcond', ↓reduceIte, evalFast4, hcond, List.mem_singleton]
          constructor
          · rintro rfl; exact ⟨[.c2, .c1, .c0], rfl, rfl⟩
          · rintro ⟨st, rfl, rfl⟩; rfl
      · rw [ite_eq_right hcond] at hp; nomatch hp
  | .glueK3 q a b w, vs, hp => by
      unfold progVarsLive at hp
      cases hq : progVarsLive q with
      | none => rw [hq] at hp; nomatch hp
      | some vq =>
          rw [hq] at hp; dsimp only at hp
          by_cases hc : (vq.contains a && vq.contains b && Nat.blt vq.length 900000) = true
          · rw [ite_eq_left hc, Option.some.injEq] at hp
            obtain ⟨hnd_q, _, hfst_q, hlen_q, hmem_q⟩ := evalFast4_spec q vq hq
            simp only [Bool.and_eq_true, List.contains_iff_mem, Nat.blt_eq] at hc
            rcases hc with ⟨⟨ha_in, hb_in⟩, hvq_lt⟩
            have hfa : ∃ ia, findVarIdx vq a 0 = some ia := by
              cases hf : findVarIdx vq a 0 with
              | none => exact False.elim (((findVarIdx_none_iff vq a 0).1 hf) ha_in)
              | some ia => exact ⟨ia, rfl⟩
            have hfb : ∃ ib, findVarIdx vq b 0 = some ib := by
              cases hf : findVarIdx vq b 0 with
              | none => exact False.elim (((findVarIdx_none_iff vq b 0).1 hf) hb_in)
              | some ib => exact ⟨ib, rfl⟩
            obtain ⟨ia, hia⟩ := hfa
            obtain ⟨ib, hib⟩ := hfb
            obtain ⟨ka, hka, hia_eq, hget_a⟩ := findVarIdx_some_spec vq a 0 ia hnd_q hia
            obtain ⟨kb, hkb, hib_eq, hget_b⟩ := findVarIdx_some_spec vq b 0 ib hnd_q hib
            rw [Nat.zero_add] at hia_eq hib_eq
            subst ia ib
            rcases hev : evalFast4 q with ⟨vq', stsQ⟩
            have hvq_eq : vq' = vq := by rw [← hfst_q, hev]
            subst vq'
            by_cases hw_c : vq.contains w = true
            · rw [ite_eq_left hw_c] at hp; subst vs
              have hw_in : w ∈ vq := List.contains_iff_mem.1 hw_c
              have hfw : ∃ iw, findVarIdx vq w 0 = some iw := by
                cases hf : findVarIdx vq w 0 with
                | none => exact False.elim (((findVarIdx_none_iff vq w 0).1 hf) hw_in)
                | some iw => exact ⟨iw, rfl⟩
              obtain ⟨iw, hiw⟩ := hfw
              obtain ⟨kw, hkw, hiw_eq, hget_w⟩ := findVarIdx_some_spec vq w 0 iw hnd_q hiw
              rw [Nat.zero_add] at hiw_eq; subst iw
              have heval_g : evalFast4 (.glueK3 q a b w) = (vq, glueOldW ka kb kw stsQ []) := by
                simp [evalFast4, hev, hia, hib, hiw]
              refine ⟨hnd_q, by omega, by rw [heval_g], ?_, ?_⟩
              · intro st hst
                rw [heval_g] at hst; dsimp only at hst
                rw [mem_glueOldW] at hst
                rcases hst with hnil | ⟨hsQ, _⟩
                · nomatch hnil
                · exact hlen_q st (by simpa [hev] using hsQ)
              · intro fs
                rw [heval_g]; dsimp only
                simp only [evalK3ProgCanonFast, evalGlueStep, List.mem_flatMap, List.mem_filter]
                constructor
                · rintro ⟨fs0, hfs0, fs1, hfs1, fs2, hfs2, hfs3, htri⟩
                  obtain ⟨st, hstQ, rfl⟩ := (hmem_q fs0).1 hfs0
                  have hst_in : st ∈ stsQ := by simpa [hev] using hstQ
                  have hst_len : st.length = vq.length := hlen_q st hstQ
                  have hla := lookupCol_toFS_of_get vq st ka hka hnd_q hst_len
                  have hlb := lookupCol_toFS_of_get vq st kb hkb hnd_q hst_len
                  have hlw := lookupCol_toFS_of_get vq st kw hkw hnd_q hst_len
                  rw [hget_a] at hla; rw [hget_b] at hlb; rw [hget_w] at hlw
                  have hext_a : extendVar a (toFS vq st) = [toFS vq st] := by simp [extendVar, hla]
                  rw [hext_a, List.mem_singleton] at hfs1; subst hfs1
                  have hext_b : extendVar b (toFS vq st) = [toFS vq st] := by simp [extendVar, hlb]
                  rw [hext_b, List.mem_singleton] at hfs2; subst hfs2
                  have hext_w : extendVar w (toFS vq st) = [toFS vq st] := by simp [extendVar, hlw]
                  rw [hext_w, List.mem_singleton] at hfs3; subst hfs3
                  simp only [checkTriOnState, hla, hlb, hlw, properTri_old_eq] at htri
                  exact ⟨st, (mem_glueOldW ka kb kw stsQ [] st).2 (Or.inr ⟨hst_in, htri⟩), rfl⟩
                · rintro ⟨st, hst_g, rfl⟩
                  rcases (mem_glueOldW ka kb kw stsQ [] st).1 hst_g with hnil | ⟨hst_in, htri⟩
                  · nomatch hnil
                  · have hstQ : st ∈ (evalFast4 q).2 := by simpa [hev] using hst_in
                    have hst_len : st.length = vq.length := hlen_q st hstQ
                    have hla := lookupCol_toFS_of_get vq st ka hka hnd_q hst_len
                    have hlb := lookupCol_toFS_of_get vq st kb hkb hnd_q hst_len
                    have hlw := lookupCol_toFS_of_get vq st kw hkw hnd_q hst_len
                    rw [hget_a] at hla; rw [hget_b] at hlb; rw [hget_w] at hlw
                    refine ⟨toFS vq st, (hmem_q _).2 ⟨st, hstQ, rfl⟩,
                      toFS vq st, by simp [extendVar, hla],
                      toFS vq st, by simp [extendVar, hlb],
                      by simp [extendVar, hlw], ?_⟩
                    simp [checkTriOnState, hla, hlb, hlw, properTri_old_eq, htri]
            · rw [ite_eq_right hw_c] at hp; subst vs
              have hw_not : w ∉ vq := fun hm => hw_c (List.contains_iff_mem.2 hm)
              have hiw : findVarIdx vq w 0 = none := (findVarIdx_none_iff vq w 0).2 hw_not
              have heval_g : evalFast4 (.glueK3 q a b w) = (w :: vq, glueNewW ka kb stsQ []) := by
                simp [evalFast4, hev, hia, hib, hiw]
              refine ⟨List.nodup_cons.2 ⟨hw_not, hnd_q⟩, by simp; omega, by rw [heval_g], ?_, ?_⟩
              · intro st hst
                rw [heval_g] at hst; dsimp only at hst
                rcases (mem_glueNewW ka kb stsQ [] st).1 hst with hnil | ⟨s, hs, _, _, _, rfl | rfl⟩
                · nomatch hnil
                · simp [hlen_q s (by simpa [hev] using hs)]
                · simp [hlen_q s (by simpa [hev] using hs)]
              · intro fs
                rw [heval_g]; dsimp only
                simp only [evalK3ProgCanonFast, evalGlueStep, List.mem_flatMap, List.mem_filter]
                constructor
                · rintro ⟨fs0, hfs0, fs1, hfs1, fs2, hfs2, hfs3, htri⟩
                  obtain ⟨st, hstQ, rfl⟩ := (hmem_q fs0).1 hfs0
                  have hst_in : st ∈ stsQ := by simpa [hev] using hstQ
                  have hst_len : st.length = vq.length := hlen_q st hstQ
                  have hla := lookupCol_toFS_of_get vq st ka hka hnd_q hst_len
                  have hlb := lookupCol_toFS_of_get vq st kb hkb hnd_q hst_len
                  have hlw := lookupCol_toFS_of_not_mem vq st w hw_not
                  rw [hget_a] at hla; rw [hget_b] at hlb
                  have hext_a : extendVar a (toFS vq st) = [toFS vq st] := by simp [extendVar, hla]
                  rw [hext_a, List.mem_singleton] at hfs1; subst hfs1
                  have hext_b : extendVar b (toFS vq st) = [toFS vq st] := by simp [extendVar, hlb]
                  rw [hext_b, List.mem_singleton] at hfs2; subst hfs2
                  simp only [extendVar, hlw, List.mem_map] at hfs3
                  obtain ⟨cw, _, rfl⟩ := hfs3
                  have hwa : (w == a) = false := beq_false_of_ne (fun he => hw_not (he ▸ ha_in))
                  have hwb : (w == b) = false := beq_false_of_ne (fun he => hw_not (he ▸ hb_in))
                  simp only [checkTriOnState, lookupCol, hwa, hwb, beq_self_eq_true,
                    Bool.false_eq_true, ↓reduceIte, hla, hlb] at htri
                  obtain ⟨d1, d2, hot, rfl | rfl⟩ := (properTri_new_iff _ _ cw).1 htri
                  · exact ⟨d1 :: st, (mem_glueNewW ka kb stsQ [] _).2
                      (Or.inr ⟨st, hst_in, d1, d2, hot, Or.inl rfl⟩), rfl⟩
                  · exact ⟨d2 :: st, (mem_glueNewW ka kb stsQ [] _).2
                      (Or.inr ⟨st, hst_in, d1, d2, hot, Or.inr rfl⟩), rfl⟩
                · rintro ⟨stNew, hst_g, rfl⟩
                  rcases (mem_glueNewW ka kb stsQ [] stNew).1 hst_g with hnil | ⟨st, hst_in, d1, d2, hot, rfl | rfl⟩
                  · nomatch hnil
                  · have hstQ : st ∈ (evalFast4 q).2 := by simpa [hev] using hst_in
                    have hst_len : st.length = vq.length := hlen_q st hstQ
                    have hla := lookupCol_toFS_of_get vq st ka hka hnd_q hst_len
                    have hlb := lookupCol_toFS_of_get vq st kb hkb hnd_q hst_len
                    have hlw := lookupCol_toFS_of_not_mem vq st w hw_not
                    rw [hget_a] at hla; rw [hget_b] at hlb
                    have hwa : (w == a) = false := beq_false_of_ne (fun he => hw_not (he ▸ ha_in))
                    have hwb : (w == b) = false := beq_false_of_ne (fun he => hw_not (he ▸ hb_in))
                    have htri : properTri (kcolToFin (getAtC st ka)) (kcolToFin (getAtC st kb)) (kcolToFin d1) = true :=
                      (properTri_new_iff _ _ _).2 ⟨d1, d2, hot, Or.inl rfl⟩
                    have hcons1 : toFS (w :: vq) (d1 :: st) = (w, kcolToFin d1) :: toFS vq st := rfl
                    rw [hcons1]
                    refine ⟨toFS vq st, (hmem_q _).2 ⟨st, hstQ, rfl⟩,
                      toFS vq st, by simp [extendVar, hla],
                      toFS vq st, by simp [extendVar, hlb],
                      by simp only [extendVar, hlw, List.mem_map];
                         exact ⟨kcolToFin d1, mem_fin4List _, rfl⟩, ?_⟩
                    simp [checkTriOnState, lookupCol, hwa, hwb, hla, hlb, htri]
                  · have hstQ : st ∈ (evalFast4 q).2 := by simpa [hev] using hst_in
                    have hst_len : st.length = vq.length := hlen_q st hstQ
                    have hla := lookupCol_toFS_of_get vq st ka hka hnd_q hst_len
                    have hlb := lookupCol_toFS_of_get vq st kb hkb hnd_q hst_len
                    have hlw := lookupCol_toFS_of_not_mem vq st w hw_not
                    rw [hget_a] at hla; rw [hget_b] at hlb
                    have hwa : (w == a) = false := beq_false_of_ne (fun he => hw_not (he ▸ ha_in))
                    have hwb : (w == b) = false := beq_false_of_ne (fun he => hw_not (he ▸ hb_in))
                    have htri : properTri (kcolToFin (getAtC st ka)) (kcolToFin (getAtC st kb)) (kcolToFin d2) = true :=
                      (properTri_new_iff _ _ _).2 ⟨d1, d2, hot, Or.inr rfl⟩
                    have hcons2 : toFS (w :: vq) (d2 :: st) = (w, kcolToFin d2) :: toFS vq st := rfl
                    rw [hcons2]
                    refine ⟨toFS vq st, (hmem_q _).2 ⟨st, hstQ, rfl⟩,
                      toFS vq st, by simp [extendVar, hla],
                      toFS vq st, by simp [extendVar, hlb],
                      by simp only [extendVar, hlw, List.mem_map];
                         exact ⟨kcolToFin d2, mem_fin4List _, rfl⟩, ?_⟩
                    simp [checkTriOnState, lookupCol, hwa, hwb, hla, hlb, htri]
          · rw [ite_eq_right hc] at hp; nomatch hp
  | .forgetVertex q h, vs, hp => by
      unfold progVarsLive at hp
      cases hq : progVarsLive q with
      | none => rw [hq] at hp; nomatch hp
      | some vq =>
          rw [hq, Option.some.injEq] at hp; subst vs
          obtain ⟨hnd_q, hlen_vq, hfst_q, hlen_q, hmem_q⟩ := evalFast4_spec q vq hq
          rcases hev : evalFast4 q with ⟨vq', stsQ⟩
          have hvq_eq : vq' = vq := by rw [← hfst_q, hev]
          subst vq'
          cases hfh : findVarIdx vq h 0 with
          | none =>
              have hh_not : h ∉ vq := (findVarIdx_none_iff vq h 0).1 hfh
              have hflt_eq : vq.filter (· != h) = vq :=
                List.filter_eq_self.2 (fun x hx => bne_iff_ne.2 (fun he => hh_not (he ▸ hx)))
              have heval_f : evalFast4 (.forgetVertex q h) = (vq, stsQ) := by
                simp [evalFast4, hev, hfh]
              rw [hflt_eq]
              refine ⟨hnd_q, hlen_vq, by rw [heval_f], ?_, ?_⟩
              · intro st hst; rw [heval_f] at hst; exact hlen_q st (by simpa [hev] using hst)
              · intro fs
                rw [heval_f]; dsimp only
                simp only [evalK3ProgCanonFast, mem_dedupFast, List.mem_map]
                have herase_noop : ∀ st : List KCol4, eraseVar h (toFS vq st) = toFS vq st := by
                  intro st
                  apply List.filter_eq_self.2
                  intro p hp_in
                  have hmap : ∀ (xs : List Nat) (ys : List KCol4),
                      (List.zipWith (fun x y => (x, kcolToFin y)) xs ys).map Prod.fst = xs.take ys.length := by
                    intro xs; induction xs with
                    | nil => intro ys; simp
                    | cons x xs' ih => intro ys; cases ys with | nil => simp | cons _ ys' => simp [List.zipWith_cons_cons, ih ys']
                  have hp_mem : p.1 ∈ vq := by
                    have h1 := List.mem_map_of_mem (f := Prod.fst) hp_in
                    unfold toFS at h1
                    rw [hmap vq st] at h1
                    exact List.mem_of_mem_take h1
                  exact bne_iff_ne.2 (fun he => hh_not (he ▸ hp_mem))
                constructor
                · rintro ⟨fs0, hfs0, rfl⟩
                  obtain ⟨st, hstQ, rfl⟩ := (hmem_q fs0).1 hfs0
                  rw [herase_noop]
                  exact ⟨st, by simpa [hev] using hstQ, rfl⟩
                · rintro ⟨st, hst_in, rfl⟩
                  have hstQ : st ∈ (evalFast4 q).2 := by simpa [hev] using hst_in
                  exact ⟨toFS vq st, (hmem_q _).2 ⟨st, hstQ, rfl⟩, herase_noop st⟩
          | some ih =>
              obtain ⟨kh, hkh, hih_eq, hget_h⟩ := findVarIdx_some_spec vq h 0 ih hnd_q hfh
              rw [Nat.zero_add] at hih_eq; subst ih
              have hdrop_eq : dropAtVar kh vq = vq.filter (· != h) := by
                rw [← hget_h]; exact dropAtVar_eq_filter vq kh hkh hnd_q
              have heval_f : evalFast4 (.forgetVertex q h) =
                  (dropAtVar kh vq, ftToListAux (forgetInsertAll kh stsQ .empty) [] []) := by
                simp [evalFast4, hev, hfh]
              have hsts_le : ∀ st ∈ stsQ, st.length ≤ 999999 := by
                intro st hst
                have := hlen_q st (by simpa [hev] using hst); omega
              have hlen_dropC : ∀ (xs : List KCol4), kh < xs.length → (dropAtC kh xs).length = xs.length - 1 := by
                clear * -
                intro xs hlt
                induction xs generalizing kh with
                | nil => simp at hlt
                | cons _ xr ih =>
                    cases kh with
                    | zero => simp [dropAtC]
                    | succ k' =>
                        have hk' : k' < xr.length := by simp at hlt; omega
                        simp [dropAtC, ih k' hk']; omega
              have hlen_dropV : (dropAtVar kh vq).length = vq.length - 1 := by
                clear * - hkh
                induction vq generalizing kh with
                | nil => simp at hkh
                | cons _ vr ih =>
                    cases kh with
                    | zero => simp [dropAtVar]
                    | succ k' =>
                        have hk' : k' < vr.length := by simp at hkh; omega
                        simp [dropAtVar, ih k' hk']; omega
              rw [← hdrop_eq]
              refine ⟨hdrop_eq ▸ List.Nodup.filter _ hnd_q, by omega, by rw [heval_f], ?_, ?_⟩
              · intro ys hys
                rw [heval_f] at hys; dsimp only at hys
                rw [mem_ftToListAux] at hys
                rcases hys with ⟨sfx, hm, hy_eq⟩ | hnil
                · simp only [List.reverse_nil, List.nil_append] at hy_eq
                  subst sfx
                  rcases (ftMem_forgetInsertAll stsQ kh .empty ys hsts_le).1 hm with hemp | ⟨st, hst, rfl⟩
                  · cases hemp
                  · have hst_len : st.length = vq.length := hlen_q st (by simpa [hev] using hst)
                    rw [hlen_dropC st (by omega), hlen_dropV, hst_len]
                · nomatch hnil
              · intro fs
                rw [heval_f]; dsimp only
                simp only [evalK3ProgCanonFast, mem_dedupFast, List.mem_map, mem_ftToListAux,
                  List.reverse_nil, List.nil_append, List.not_mem_nil, or_false]
                constructor
                · rintro ⟨fs0, hfs0, rfl⟩
                  obtain ⟨st, hstQ, rfl⟩ := (hmem_q fs0).1 hfs0
                  have hst_in : st ∈ stsQ := by simpa [hev] using hstQ
                  have hst_len : st.length = vq.length := hlen_q st hstQ
                  refine ⟨dropAtC kh st, ⟨dropAtC kh st,
                    (ftMem_forgetInsertAll stsQ kh .empty _ hsts_le).2 (Or.inr ⟨st, hst_in, rfl⟩), rfl⟩, ?_⟩
                  rw [← hget_h]
                  exact toFS_dropAt vq st kh hkh hnd_q hst_len
                · rintro ⟨ys, ⟨sfx, hm, hy_eq⟩, rfl⟩
                  subst sfx
                  rcases (ftMem_forgetInsertAll stsQ kh .empty ys hsts_le).1 hm with hemp | ⟨st, hst_in, rfl⟩
                  · cases hemp
                  · have hstQ : st ∈ (evalFast4 q).2 := by simpa [hev] using hst_in
                    have hst_len : st.length = vq.length := hlen_q st hstQ
                    refine ⟨toFS vq st, (hmem_q _).2 ⟨st, hstQ, rfl⟩, ?_⟩
                    rw [← hget_h]
                    exact (toFS_dropAt vq st kh hkh hnd_q hst_len).symm

/-! ### 4. 1-Pass Boundary Canonicalizer `canonRingPass` + `completePerms` Equivalence -/

def validMS (m0 m1 m2 m3 used : Nat) : Bool :=
  Nat.ble used 4 &&
  [m0, m1, m2, m3].all (fun x => Nat.blt x used || Nat.beq x 4) &&
  (List.range used).all (fun u => [m0, m1, m2, m3].contains u) &&
  (([m0, m1, m2, m3].filter (· != 4)).length == used)

def permAgrees (σ : Color4 × Color4 × Color4 × Color4) (m0 m1 m2 m3 : Nat) : Bool :=
  (Nat.beq m0 4 || Nat.beq (applyPermTuple σ 0).val m0) &&
  (Nat.beq m1 4 || Nat.beq (applyPermTuple σ 1).val m1) &&
  (Nat.beq m2 4 || Nat.beq (applyPermTuple σ 2).val m2) &&
  (Nat.beq m3 4 || Nat.beq (applyPermTuple σ 3).val m3)

def permToTup (σ : Color4 × Color4 × Color4 × Color4) : Nat × Nat × Nat × Nat :=
  ((applyPermTuple σ 0).val, (applyPermTuple σ 1).val,
   (applyPermTuple σ 2).val, (applyPermTuple σ 3).val)

def stepMS (c : KCol4) (m0 m1 m2 m3 used : Nat) : Nat × Nat × Nat × Nat × Nat × Nat :=
  match c with
  | .c0 => if Nat.beq m0 4 then (used, used, m1, m2, m3, used + 1) else (m0, m0, m1, m2, m3, used)
  | .c1 => if Nat.beq m1 4 then (used, m0, used, m2, m3, used + 1) else (m1, m0, m1, m2, m3, used)
  | .c2 => if Nat.beq m2 4 then (used, m0, m1, used, m3, used + 1) else (m2, m0, m1, m2, m3, used)
  | .c3 => if Nat.beq m3 4 then (used, m0, m1, m2, used, used + 1) else (m3, m0, m1, m2, m3, used)

def idCanonStep (sc used : Nat) : Nat × Nat :=
  if sc < used then (sc, used) else (used, used + 1)

def idMapAt (j used : Nat) : Nat := if j < used then j else 4

private def fin5Vals : List Nat := [0, 1, 2, 3, 4]

private theorem mem_fin5Vals {x : Nat} (hx : x ≤ 4) : x ∈ fin5Vals := by
  rcases (show x = 0 ∨ x = 1 ∨ x = 2 ∨ x = 3 ∨ x = 4 by omega) with rfl | rfl | rfl | rfl | rfl <;>
    decide

private theorem validMS_bounds {m0 m1 m2 m3 used : Nat} (hv : validMS m0 m1 m2 m3 used = true) :
    m0 ≤ 4 ∧ m1 ≤ 4 ∧ m2 ≤ 4 ∧ m3 ≤ 4 ∧ used ≤ 4 := by
  unfold validMS at hv
  simp only [Bool.and_eq_true, Nat.ble_eq, List.all_eq_true, Bool.or_eq_true,
    Nat.blt_eq, Nat.beq_eq] at hv
  have h0 := hv.1.1.2 m0 (by simp)
  have h1 := hv.1.1.2 m1 (by simp)
  have h2 := hv.1.1.2 m2 (by simp)
  have h3 := hv.1.1.2 m3 (by simp)
  have hu := hv.1.1.1
  omega

private theorem ms_step_check :
    (fin5Vals.all fun m0 => fin5Vals.all fun m1 => fin5Vals.all fun m2 =>
     fin5Vals.all fun m3 => fin5Vals.all fun used =>
      !validMS m0 m1 m2 m3 used ||
      kcolList4.all fun c =>
        let (d, m0', m1', m2', m3', used') := stepMS c m0 m1 m2 m3 used
        Nat.blt d 4 && validMS m0' m1' m2' m3' used' &&
        allPerms4.all fun σ =>
          !permAgrees σ m0 m1 m2 m3 ||
          (let sc := (applyPermTuple σ (kcolToFin c)).val
           let (dc, uc') := idCanonStep sc used
           if permAgrees σ m0' m1' m2' m3' then
             Nat.beq sc d && Nat.beq dc d && Nat.beq uc' used' && Nat.ble sc used
           else
             Nat.blt used sc)) = true := by decide

private theorem completePerms_check :
    (fin5Vals.all fun m0 => fin5Vals.all fun m1 => fin5Vals.all fun m2 =>
     fin5Vals.all fun m3 => fin5Vals.all fun used =>
      Nat.beq used 0 || !validMS m0 m1 m2 m3 used ||
      ((completePerms m0 m1 m2 m3 used).all (fun tup =>
         allPerms4.any fun σ => permAgrees σ m0 m1 m2 m3 && decide (tup = permToTup σ)) &&
       allPerms4.all (fun σ =>
         !permAgrees σ m0 m1 m2 m3 ||
         decide (permToTup σ ∈ completePerms m0 m1 m2 m3 used)))) = true := by decide

private theorem appPerm4_permToTup_check :
    (allPerms4.all fun σ => kcolList4.all fun c =>
      appPerm4 (permToTup σ) c == (applyPermTuple σ (kcolToFin c)).val) = true := by decide

theorem appPerm4_permToTup {σ : Color4 × Color4 × Color4 × Color4} (hσ : σ ∈ allPerms4) (c : KCol4) :
    appPerm4 (permToTup σ) c = (applyPermTuple σ (kcolToFin c)).val := by
  have h := appPerm4_permToTup_check
  simp only [List.all_eq_true, beq_iff_eq] at h
  exact h σ hσ c (mem_kcolList4 c)

theorem completePerms_iff {m0 m1 m2 m3 used : Nat}
    (hu_pos : 0 < used) (hv : validMS m0 m1 m2 m3 used = true)
    (tup : Nat × Nat × Nat × Nat) :
    tup ∈ completePerms m0 m1 m2 m3 used ↔
      ∃ σ ∈ allPerms4, permAgrees σ m0 m1 m2 m3 = true ∧ tup = permToTup σ := by
  obtain ⟨h0, h1, h2, h3, hu⟩ := validMS_bounds hv
  have hu_ne : Nat.beq used 0 = false := by
    cases used with
    | zero => omega
    | succ _ => rfl
  have hc := completePerms_check
  simp only [List.all_eq_true] at hc
  have hrow := hc m0 (mem_fin5Vals h0) m1 (mem_fin5Vals h1) m2 (mem_fin5Vals h2)
    m3 (mem_fin5Vals h3) used (mem_fin5Vals hu)
  rw [hu_ne, hv] at hrow
  simp only [Bool.not_true, Bool.false_or, Bool.and_eq_true, List.all_eq_true,
    List.any_eq_true, decide_eq_true_eq] at hrow
  constructor
  · intro htup; exact hrow.1 tup htup
  · rintro ⟨σ, hσ, hag, rfl⟩
    have h2' := hrow.2 σ hσ
    simpa [hag] using h2'

private theorem canonLoop_id_step (w fuel pos sc used out : Nat)
    (hsc : FastTangleExec.col w pos = sc) (hsc4 : sc < 4) (hu : used ≤ 4) (hle : sc ≤ used) :
    FastTangleExec.canonLoop w (fuel + 1) pos
      (idMapAt 0 used) (idMapAt 1 used) (idMapAt 2 used) (idMapAt 3 used) used out =
    let (dc, uc') := idCanonStep sc used
    FastTangleExec.canonLoop w fuel (pos + 1)
      (idMapAt 0 uc') (idMapAt 1 uc') (idMapAt 2 uc') (idMapAt 3 uc') uc'
      (Nat.lor out (dc <<< (2 * pos))) := by
  conv_lhs => unfold FastTangleExec.canonLoop
  rw [hsc]
  have hshl : ∀ x s, FastTangleExec.shlFast x s = x <<< s := FastTangleBridge.shlFast_eq
  rcases (show sc = 0 ∨ sc = 1 ∨ sc = 2 ∨ sc = 3 by omega) with rfl | rfl | rfl | rfl <;>
    rcases (show used = 0 ∨ used = 1 ∨ used = 2 ∨ used = 3 ∨ used = 4 by omega) with
      rfl | rfl | rfl | rfl | rfl <;>
    (first | omega | norm_num [idMapAt, idCanonStep, hshl, Nat.lor_eq])

private theorem canonLoop_preserves_low :
    ∀ (w fuel p m0 m1 m2 m3 nxt acc t : Nat),
      t < p →
      FastTangleExec.col (FastTangleExec.canonLoop w fuel p m0 m1 m2 m3 nxt acc) t =
        FastTangleExec.col acc t
  | _, 0, _, _, _, _, _, _, _, _, _ => rfl
  | w, fuel + 1, p, m0, m1, m2, m3, nxt, acc, t, ht => by
      have hlow : ∀ d : Nat, FastTangleExec.col (acc ||| FastTangleExec.shlFast d (2 * p)) t =
          FastTangleExec.col acc t := by
        intro d
        rw [FastTangleBridge.shlFast_eq, ← FastTangleBridge.col_eq, ← FastTangleBridge.col_eq]
        exact DCheck.S1.col_or_low acc d p t ht
      conv_lhs => unfold FastTangleExec.canonLoop
      rcases (show FastTangleExec.col w p = 0 ∨ FastTangleExec.col w p = 1 ∨
              FastTangleExec.col w p = 2 ∨ FastTangleExec.col w p = 3 by
                have := DCheck.S1.col_lt w p; rw [FastTangleBridge.col_eq] at this; omega)
        with hc | hc | hc | hc <;> rw [hc]
      · simp only [beq_self_eq_true, show (0 == 1) = false from rfl,
          show (0 == 2) = false from rfl, show (0 == 3) = false from rfl,
          Bool.false_eq_true, ↓reduceIte]
        by_cases h4 : (m0 == 4) = true <;>
          simp only [h4, ↓reduceIte, Bool.false_eq_true,
            canonLoop_preserves_low w fuel (p + 1) _ _ _ _ _ _ t (by omega), hlow]
      · simp only [beq_self_eq_true, show (1 == 0) = false from rfl,
          show (1 == 2) = false from rfl, show (1 == 3) = false from rfl,
          Bool.false_eq_true, ↓reduceIte]
        by_cases h4 : (m1 == 4) = true <;>
          simp only [h4, ↓reduceIte, Bool.false_eq_true,
            canonLoop_preserves_low w fuel (p + 1) _ _ _ _ _ _ t (by omega), hlow]
      · simp only [beq_self_eq_true, show (2 == 0) = false from rfl,
          show (2 == 1) = false from rfl, show (2 == 3) = false from rfl,
          Bool.false_eq_true, ↓reduceIte]
        by_cases h4 : (m2 == 4) = true <;>
          simp only [h4, ↓reduceIte, Bool.false_eq_true,
            canonLoop_preserves_low w fuel (p + 1) _ _ _ _ _ _ t (by omega), hlow]
      · simp only [beq_self_eq_true, show (3 == 0) = false from rfl,
          show (3 == 1) = false from rfl, show (3 == 2) = false from rfl,
          Bool.false_eq_true, ↓reduceIte]
        by_cases h4 : (m3 == 4) = true <;>
          simp only [h4, ↓reduceIte, Bool.false_eq_true,
            canonLoop_preserves_low w fuel (p + 1) _ _ _ _ _ _ t (by omega), hlow]

private theorem lor_shl_lt_pow {out d pos : Nat} (hout : out < 2 ^ (2 * pos)) (hd : d < 4) :
    Nat.lor out (d <<< (2 * pos)) < 2 ^ (2 * (pos + 1)) := by
  have hhigh : ∀ j, 2 * pos ≤ j → out.testBit j = false :=
    fun j hj => Nat.testBit_lt_two_pow (lt_of_lt_of_le hout (Nat.pow_le_pow_right (by omega) hj))
  have hhigh' : ∀ j, 2 * (pos + 1) ≤ j → (out ||| (d <<< (2 * pos))).testBit j = false :=
    DCheck.S1.or_high out d pos hd hhigh
  by_contra hge
  have hle : 2 ^ (2 * (pos + 1)) ≤ Nat.lor out (d <<< (2 * pos)) := by omega
  have hne : Nat.lor out (d <<< (2 * pos)) ≠ 0 := by
    have : 0 < 2 ^ (2 * (pos + 1)) := by positivity
    omega
  have hlog : 2 * (pos + 1) ≤ Nat.log2 (Nat.lor out (d <<< (2 * pos))) :=
    (Nat.le_log2 hne).2 hle
  have htb := Nat.testBit_log2 hne
  have hf := hhigh' _ hlog
  change (Nat.lor out (d <<< (2 * pos))).testBit _ = false at hf
  rw [htb] at hf; cases hf

private theorem canonLoop_gt_ne (w fuel pos sc used out : Nat)
    (hsc : FastTangleExec.col w pos = sc) (hsc4 : sc < 4) (hlt : used < sc)
    (hhigh : ∀ j, 2 * pos ≤ j → out.testBit j = false) :
    FastTangleExec.canonLoop w (fuel + 1) pos
      (idMapAt 0 used) (idMapAt 1 used) (idMapAt 2 used) (idMapAt 3 used) used out ≠ w := by
  intro heq
  have hcol_out : FastTangleExec.col (out ||| FastTangleExec.shlFast used (2 * pos)) pos = used := by
    rw [FastTangleBridge.shlFast_eq, ← FastTangleBridge.col_eq]
    exact DCheck.S1.col_or_top out used pos (by omega) hhigh
  have hstep_col :
      FastTangleExec.col (FastTangleExec.canonLoop w (fuel + 1) pos
        (idMapAt 0 used) (idMapAt 1 used) (idMapAt 2 used) (idMapAt 3 used) used out) pos = used := by
    conv_lhs => unfold FastTangleExec.canonLoop
    rw [hsc]
    rcases (show sc = 0 ∨ sc = 1 ∨ sc = 2 ∨ sc = 3 by omega) with rfl | rfl | rfl | rfl <;>
      rcases (show used = 0 ∨ used = 1 ∨ used = 2 ∨ used = 3 by omega) with rfl | rfl | rfl | rfl <;>
      (first | omega |
        (norm_num [idMapAt];
         rw [canonLoop_preserves_low w fuel (pos + 1) _ _ _ _ _ _ pos (by omega), hcol_out]))
  rw [heq, hsc] at hstep_col
  omega

private theorem stepMS_agrees_mono (σ : Color4 × Color4 × Color4 × Color4)
    (c : KCol4) (m0 m1 m2 m3 used : Nat) :
    permAgrees σ (stepMS c m0 m1 m2 m3 used).2.1 (stepMS c m0 m1 m2 m3 used).2.2.1
      (stepMS c m0 m1 m2 m3 used).2.2.2.1 (stepMS c m0 m1 m2 m3 used).2.2.2.2.1 = true →
    permAgrees σ m0 m1 m2 m3 = true := by
  unfold stepMS permAgrees
  cases c with
  | c0 => by_cases h : Nat.beq m0 4 = true <;> simp_all
  | c1 => by_cases h : Nat.beq m1 4 = true <;> simp_all
  | c2 => by_cases h : Nat.beq m2 4 = true <;> simp_all
  | c3 => by_cases h : Nat.beq m3 4 = true <;> simp_all

private theorem canonRingPass_step (idx : Nat) (rest : List Nat) (st : List KCol4)
    (pos m0 m1 m2 m3 used out : Nat) :
    canonRingPass (idx :: rest) st (2 * pos) m0 m1 m2 m3 used out =
      let (d, m0', m1', m2', m3', used') := stepMS (getAtC st idx) m0 m1 m2 m3 used
      canonRingPass rest st (2 * (pos + 1)) m0' m1' m2' m3' used' (Nat.lor out (d <<< (2 * pos))) := by
  have hsh : 2 * pos + 2 = 2 * (pos + 1) := by omega
  conv_lhs => unfold canonRingPass
  unfold stepMS
  cases getAtC st idx with
  | c0 => by_cases h : Nat.beq m0 4 = true <;> simp [h, hsh]
  | c1 => by_cases h : Nat.beq m1 4 = true <;> simp [h, hsh]
  | c2 => by_cases h : Nat.beq m2 4 = true <;> simp [h, hsh]
  | c3 => by_cases h : Nat.beq m3 4 = true <;> simp [h, hsh]

private theorem canonRingPass_agrees_mono (rIdxs : List Nat) (st : List KCol4)
    (pos m0 m1 m2 m3 used out : Nat) (σ : Color4 × Color4 × Color4 × Color4) :
    permAgrees σ
      (canonRingPass rIdxs st (2 * pos) m0 m1 m2 m3 used out).2.1
      (canonRingPass rIdxs st (2 * pos) m0 m1 m2 m3 used out).2.2.1
      (canonRingPass rIdxs st (2 * pos) m0 m1 m2 m3 used out).2.2.2.1
      (canonRingPass rIdxs st (2 * pos) m0 m1 m2 m3 used out).2.2.2.2.1 = true →
    permAgrees σ m0 m1 m2 m3 = true := by
  induction rIdxs generalizing pos m0 m1 m2 m3 used out with
  | nil => intro h; exact h
  | cons idx rest ih =>
      intro h
      rw [canonRingPass_step] at h
      rcases hstep : stepMS (getAtC st idx) m0 m1 m2 m3 used with ⟨d, m0', m1', m2', m3', used'⟩
      have h1 := stepMS_agrees_mono σ (getAtC st idx) m0 m1 m2 m3 used
      rw [hstep] at h h1
      exact h1 (ih (pos + 1) m0' m1' m2' m3' used' (Nat.lor out (d <<< (2 * pos))) h)

private theorem code_lt_pow (f : Nat → Nat) (hf : ∀ s, f s < 4) :
    ∀ n, FastTangleExec.code f n < 2 ^ (2 * n)
  | 0 => by simp [FastTangleExec.code]
  | n + 1 => by
      unfold FastTangleExec.code
      rw [FastTangleBridge.shlFast_eq]
      exact lor_shl_lt_pow (code_lt_pow f hf n) (hf n)

private theorem eq_of_col_eq_lt :
    ∀ (n a b : Nat), a < 2 ^ (2 * n) → b < 2 ^ (2 * n) →
      (∀ t < n, FastTangleExec.col a t = FastTangleExec.col b t) → a = b := by
  intro n a b ha hb hcol
  apply Nat.eq_of_testBit_eq
  intro j
  by_cases hj : 2 * n ≤ j
  · have h1 : a.testBit j = false :=
      Nat.testBit_lt_two_pow (lt_of_lt_of_le ha (Nat.pow_le_pow_right (by omega) hj))
    have h2 : b.testBit j = false :=
      Nat.testBit_lt_two_pow (lt_of_lt_of_le hb (Nat.pow_le_pow_right (by omega) hj))
    rw [h1, h2]
  · have ht : j / 2 < n := by omega
    have hc := hcol (j / 2) ht
    unfold FastTangleExec.col at hc
    change (a >>> (2 * (j / 2))) % 2 ^ 2 = (b >>> (2 * (j / 2))) % 2 ^ 2 at hc
    have hmod_lt : j % 2 < 2 := by omega
    have hj_eq : j = 2 * (j / 2) + j % 2 := by omega
    have htb_a : ((a >>> (2 * (j / 2))) % 2 ^ 2).testBit (j % 2) = a.testBit j := by
      rw [Nat.testBit_mod_two_pow, decide_eq_true hmod_lt, Bool.true_and,
          Nat.testBit_shiftRight, ← hj_eq]
    have htb_b : ((b >>> (2 * (j / 2))) % 2 ^ 2).testBit (j % 2) = b.testBit j := by
      rw [Nat.testBit_mod_two_pow, decide_eq_true hmod_lt, Bool.true_and,
          Nat.testBit_shiftRight, ← hj_eq]
    rw [← htb_a, ← htb_b, hc]

theorem canonRingPass_loop :
    ∀ (rIdxs : List Nat) (st : List KCol4) (pos m0 m1 m2 m3 used out : Nat),
      validMS m0 m1 m2 m3 used = true →
      out < 2 ^ (2 * pos) →
      let (arcCode, m0f, m1f, m2f, m3f, usedf) := canonRingPass rIdxs st (2 * pos) m0 m1 m2 m3 used out
      arcCode < 2 ^ (2 * (pos + rIdxs.length)) ∧
      validMS m0f m1f m2f m3f usedf = true ∧
      ∀ (σ : Color4 × Color4 × Color4 × Color4), σ ∈ allPerms4 →
        permAgrees σ m0 m1 m2 m3 = true →
        ∀ (w : Nat), w < 2 ^ (2 * (pos + rIdxs.length)) →
          (∀ t < pos, FastTangleExec.col w t = FastTangleExec.col out t) →
          (∀ s (hs : s < rIdxs.length),
            FastTangleExec.col w (pos + s) =
              (applyPermTuple σ (kcolToFin (getAtC st (rIdxs[s]'hs)))).val) →
          ((FastTangleExec.canonLoop w rIdxs.length pos
              (idMapAt 0 used) (idMapAt 1 used) (idMapAt 2 used) (idMapAt 3 used) used out = w) ↔
            permAgrees σ m0f m1f m2f m3f = true) ∧
          (permAgrees σ m0f m1f m2f m3f = true → w = arcCode)
  | [], _, pos, m0, m1, m2, m3, used, out, hv, hout => by
      simp only [canonRingPass, List.length_nil, Nat.add_zero]
      refine ⟨hout, hv, fun σ _ hag w hw hlow _ => ?_⟩
      simp only [FastTangleExec.canonLoop, hag, iff_true, true_implies]
      have heq_wo : w = out :=
        eq_of_col_eq_lt pos w out hw hout (fun t ht => hlow t ht)
      exact ⟨heq_wo.symm, heq_wo⟩
  | idx :: rest, st, pos, m0, m1, m2, m3, used, out, hv, hout => by
      rw [canonRingPass_step]
      rcases hstep : stepMS (getAtC st idx) m0 m1 m2 m3 used with ⟨d, m0', m1', m2', m3', used'⟩
      dsimp only
      obtain ⟨vb0, vb1, vb2, vb3, vbu⟩ := validMS_bounds hv
      have hms := ms_step_check
      simp only [List.all_eq_true] at hms
      have hms1 := hms m0 (mem_fin5Vals vb0) m1 (mem_fin5Vals vb1) m2 (mem_fin5Vals vb2)
        m3 (mem_fin5Vals vb3) used (mem_fin5Vals vbu)
      rw [hv] at hms1
      simp only [Bool.not_true, Bool.false_or, List.all_eq_true] at hms1
      have hms2 := hms1 (getAtC st idx) (mem_kcolList4 _)
      rw [hstep] at hms2
      dsimp only at hms2
      simp only [Bool.and_eq_true, Nat.blt_eq, List.all_eq_true] at hms2
      rcases hms2 with ⟨⟨hd4, hv'⟩, hms_perm⟩
      have hout' : Nat.lor out (d <<< (2 * pos)) < 2 ^ (2 * (pos + 1)) := lor_shl_lt_pow hout hd4
      have hhigh : ∀ j, 2 * pos ≤ j → out.testBit j = false :=
        fun j hj => Nat.testBit_lt_two_pow (lt_of_lt_of_le hout (Nat.pow_le_pow_right (by omega) hj))
      have ih := canonRingPass_loop rest st (pos + 1) m0' m1' m2' m3' used'
        (Nat.lor out (d <<< (2 * pos))) hv' hout'
      rcases hc_rec : canonRingPass rest st (2 * (pos + 1)) m0' m1' m2' m3' used'
          (Nat.lor out (d <<< (2 * pos))) with ⟨arcCode, m0f, m1f, m2f, m3f, usedf⟩
      rw [hc_rec] at ih
      dsimp only at ih ⊢
      have hlen_eq : pos + (idx :: rest).length = pos + 1 + rest.length := by simp; omega
      rw [hlen_eq]
      refine ⟨ih.1, ih.2.1, fun σ hσ hag w hw hlow hhigh_w => ?_⟩
      have hp_row := hms_perm σ hσ
      rw [hag] at hp_row
      simp only [Bool.not_true, Bool.false_or] at hp_row
      let sc := (applyPermTuple σ (kcolToFin (getAtC st idx))).val
      have hsc_w : FastTangleExec.col w pos = sc := by
        have h0 := hhigh_w 0 (by simp)
        simpa [sc] using h0
      have hsc4 : sc < 4 := (applyPermTuple σ _).isLt
      rcases hid : idCanonStep sc used with ⟨dc, uc'⟩
      change (if permAgrees σ m0' m1' m2' m3' = true then _ else _) = true at hp_row
      rw [hid] at hp_row
      dsimp only at hp_row
      by_cases hag' : permAgrees σ m0' m1' m2' m3' = true
      · rw [ite_eq_left hag'] at hp_row
        simp only [Bool.and_eq_true, Nat.beq_eq, Nat.ble_eq] at hp_row
        rcases hp_row with ⟨⟨⟨hsc_d, hdc_d⟩, huc_eq⟩, hsc_le⟩
        subst dc uc'
        rw [List.length_cons, canonLoop_id_step w rest.length pos sc used out hsc_w hsc4 vbu hsc_le, hid]
        dsimp only
        have hlow' : ∀ t < pos + 1, FastTangleExec.col w t =
            FastTangleExec.col (Nat.lor out (d <<< (2 * pos))) t := by
          intro t ht
          rcases (show t < pos ∨ t = pos by omega) with hlt | hteq
          · rw [hlow t hlt, ← FastTangleBridge.col_eq, ← FastTangleBridge.col_eq]
            symm; exact DCheck.S1.col_or_low out d pos t hlt
          · subst t
            change sc = d at hsc_d
            rw [hsc_w, hsc_d, ← FastTangleBridge.col_eq]
            symm; exact DCheck.S1.col_or_top out d pos hd4 hhigh
        have hhigh_w' : ∀ s (hs : s < rest.length),
            FastTangleExec.col w (pos + 1 + s) =
              (applyPermTuple σ (kcolToFin (getAtC st (rest[s]'hs)))).val := by
          intro s hs
          have hs1 : s + 1 < (idx :: rest).length := by simp; omega
          have h1 := hhigh_w (s + 1) hs1
          have hadd : pos + (s + 1) = pos + 1 + s := by omega
          rw [← hadd]; simpa using h1
        exact ih.2.2 σ hσ hag' w hw hlow' hhigh_w'
      · rw [ite_eq_right hag'] at hp_row
        simp only [Nat.blt_eq] at hp_row
        have hnot_loop : FastTangleExec.canonLoop w (idx :: rest).length pos
            (idMapAt 0 used) (idMapAt 1 used) (idMapAt 2 used) (idMapAt 3 used) used out ≠ w := by
          rw [List.length_cons]
          exact canonLoop_gt_ne w rest.length pos sc used out hsc_w hsc4 hp_row hhigh
        have hnot_agf : permAgrees σ m0f m1f m2f m3f ≠ true := by
          intro hagf
          have hmono := canonRingPass_agrees_mono rest st (pos + 1) m0' m1' m2' m3' used'
            (Nat.lor out (d <<< (2 * pos))) σ
          rw [hc_rec] at hmono
          exact hag' (hmono hagf)
        exact ⟨⟨fun h => absurd h hnot_loop, fun h => absurd h hnot_agf⟩,
          fun h => absurd h hnot_agf⟩

/-! ### 5. Full `synthCapFast` / `synthBimodFast` Equivalence & `seedK3_synthesizes_valid_dict79` -/

private theorem col_code_lt (f : Nat → Nat) (hf : ∀ s, f s < 4) :
    ∀ n s, s < n → FastTangleExec.col (FastTangleExec.code f n) s = f s
  | 0, _, hs => by omega
  | n + 1, s, hs => by
      unfold FastTangleExec.code
      rw [FastTangleBridge.shlFast_eq, ← FastTangleBridge.col_eq]
      rcases (show s < n ∨ s = n by omega) with hlt | hseq
      · rw [DCheck.S1.col_or_low _ _ _ _ hlt, FastTangleBridge.col_eq]
        exact col_code_lt f hf n s hlt
      · subst s
        have hhigh : ∀ j, 2 * n ≤ j → (FastTangleExec.code f n).testBit j = false :=
          fun j hj => Nat.testBit_lt_two_pow
            (lt_of_lt_of_le (code_lt_pow f hf n) (Nat.pow_le_pow_right (by omega) hj))
        exact DCheck.S1.col_or_top _ _ _ (hf n) hhigh

private theorem stepMS_used_le (c : KCol4) (m0 m1 m2 m3 used : Nat) :
    used ≤ (stepMS c m0 m1 m2 m3 used).2.2.2.2.2 := by
  cases c with
  | c0 => by_cases h : Nat.beq m0 4 = true <;> simp [stepMS, h]
  | c1 => by_cases h : Nat.beq m1 4 = true <;> simp [stepMS, h]
  | c2 => by_cases h : Nat.beq m2 4 = true <;> simp [stepMS, h]
  | c3 => by_cases h : Nat.beq m3 4 = true <;> simp [stepMS, h]

private theorem canonRingPass_used_ge :
    ∀ (rIdxs : List Nat) (st : List KCol4) (pos m0 m1 m2 m3 used out : Nat),
      used ≤ (canonRingPass rIdxs st (2 * pos) m0 m1 m2 m3 used out).2.2.2.2.2
  | [], _, _, _, _, _, _, _, _ => Nat.le_refl _
  | idx :: rest, st, pos, m0, m1, m2, m3, used, out => by
      rw [canonRingPass_step]
      have h1 := stepMS_used_le (getAtC st idx) m0 m1 m2 m3 used
      rcases hstep : stepMS (getAtC st idx) m0 m1 m2 m3 used with ⟨d, m0', m1', m2', m3', used'⟩
      rw [hstep] at h1
      exact Nat.le_trans h1 (canonRingPass_used_ge rest st (pos + 1) m0' m1' m2' m3' used' _)

private theorem canonRingPass_used_pos (idx : Nat) (rest : List Nat) (st : List KCol4) :
    0 < (canonRingPass (idx :: rest) st 0 4 4 4 4 0 0).2.2.2.2.2 := by
  have h0 : 0 = 2 * 0 := rfl
  rw [h0, canonRingPass_step]
  have h1 : (stepMS (getAtC st idx) 4 4 4 4 0).2.2.2.2.2 = 1 := by
    cases getAtC st idx <;> rfl
  rcases hstep : stepMS (getAtC st idx) 4 4 4 4 0 with ⟨d, m0', m1', m2', m3', used'⟩
  rw [hstep] at h1; dsimp only at h1; subst used'
  exact canonRingPass_used_ge rest st 1 m0' m1' m2' m3' 1 _

private theorem mapVarIdxs_spec :
    ∀ (vs pts : List Nat),
      vs.Nodup → (∀ v ∈ pts, v ∈ vs) →
      (mapVarIdxs vs pts).length = pts.length ∧
      ∀ j (hj : j < pts.length),
        let idx := (mapVarIdxs vs pts)[j]'(by
          have : (mapVarIdxs vs pts).length = pts.length := by
            clear * -; induction pts with
            | nil => rfl
            | cons _ tl ih => simp [mapVarIdxs, ih]
          omega)
        idx < vs.length ∧ ∀ st : List KCol4, st.length = vs.length →
          (lookupCol (toFS vs st) (pts[j]'hj)).getD 0 = kcolToFin (getAtC st idx)
  | vs, [], _, _ => ⟨rfl, fun _ hj => by simp at hj⟩
  | vs, v :: rest, hnd, hmem => by
      have hv_in : v ∈ vs := hmem v List.mem_cons_self
      cases hfv : findVarIdx vs v 0 with
      | none => exact absurd hv_in ((findVarIdx_none_iff vs v 0).1 hfv)
      | some idx =>
          obtain ⟨kv, hkv, hidx_eq, hget_v⟩ := findVarIdx_some_spec vs v 0 idx hnd hfv
          rw [Nat.zero_add] at hidx_eq; subst idx
          have ih := mapVarIdxs_spec vs rest hnd (fun x hx => hmem x (List.mem_cons_of_mem _ hx))
          refine ⟨by simp [mapVarIdxs, ih.1], fun j hj => ?_⟩
          cases j with
          | zero =>
              simp only [mapVarIdxs, hfv, Option.getD_some, List.getElem_cons_zero]
              refine ⟨hkv, fun st hst => ?_⟩
              have hl := lookupCol_toFS_of_get vs st kv hkv hnd hst
              rw [hget_v] at hl; simp [hl]
          | succ j' =>
              have hj' : j' < rest.length := by simp at hj; omega
              simpa [mapVarIdxs] using ih.2 j' hj'

private theorem getD_eq_getElem {α : Type} (xs : List α) (i : Nat) (d : α) (hi : i < xs.length) :
    xs.getD i d = xs[i]'hi := by
  induction xs generalizing i with
  | nil => simp at hi
  | cons x tl ih =>
      cases i with
      | zero => rfl
      | succ i' => exact ih i' (by simp at hi; omega)

private theorem orCapPerms_inv (nbits arcCode : Nat) (cu0 cv0 : KCol4)
    (hac : arcCode < 2 ^ nbits) :
    ∀ (perms : List (Nat × Nat × Nat × Nat)) (tr : ArcTrie) (S : Nat → Nat → Prop),
      ArcTrieInv nbits 0 tr S →
      ArcTrieInv nbits 0 (orCapPerms nbits arcCode cu0 cv0 perms tr)
        (fun k b => S k b ∨
          (k = arcCode ∧ ∃ tup ∈ perms, b = 4 * appPerm4 tup cu0 + appPerm4 tup cv0))
  | [], tr, S, hInv => by
      refine ArcTrieInv_congr (fun k b => ?_) hInv
      simp
  | tup :: rest, tr, S, hInv => by
      unfold orCapPerms
      have h1 := arcTrieOr_inv nbits 0 tr S arcCode (4 * appPerm4 tup cu0 + appPerm4 tup cv0)
        hInv (by simp) (by simpa using hac)
      have h2 := orCapPerms_inv nbits arcCode cu0 cv0 hac rest _ _ h1
      refine ArcTrieInv_congr (fun k b => ?_) h2
      simp only [List.mem_cons]
      constructor
      · rintro ((hs | ⟨rfl, rfl⟩) | ⟨rfl, tup', ht', rfl⟩)
        · exact Or.inl hs
        · exact Or.inr ⟨rfl, tup, Or.inl rfl, rfl⟩
        · exact Or.inr ⟨rfl, tup', Or.inr ht', rfl⟩
      · rintro (hs | ⟨rfl, tup', rfl | ht', rfl⟩)
        · exact Or.inl (Or.inl hs)
        · exact Or.inl (Or.inr ⟨rfl, rfl⟩)
        · exact Or.inr ⟨rfl, tup', ht', rfl⟩

private theorem orBimodPerms_inv (nbits arcCode : Nat) (cu1 cv1 cu2 cv2 : KCol4)
    (hac : arcCode < 2 ^ nbits) :
    ∀ (perms : List (Nat × Nat × Nat × Nat)) (tr : ArcTrie) (S : Nat → Nat → Prop),
      ArcTrieInv nbits 0 tr S →
      ArcTrieInv nbits 0 (orBimodPerms nbits arcCode cu1 cv1 cu2 cv2 perms tr)
        (fun k b => S k b ∨
          (k = arcCode ∧ ∃ tup ∈ perms,
            b = 16 * (4 * appPerm4 tup cu1 + appPerm4 tup cv1) + (4 * appPerm4 tup cu2 + appPerm4 tup cv2)))
  | [], tr, S, hInv => by
      refine ArcTrieInv_congr (fun k b => ?_) hInv
      simp
  | tup :: rest, tr, S, hInv => by
      unfold orBimodPerms
      have h1 := arcTrieOr_inv nbits 0 tr S arcCode
        (16 * (4 * appPerm4 tup cu1 + appPerm4 tup cv1) + (4 * appPerm4 tup cu2 + appPerm4 tup cv2))
        hInv (by simp) (by simpa using hac)
      have h2 := orBimodPerms_inv nbits arcCode cu1 cv1 cu2 cv2 hac rest _ _ h1
      refine ArcTrieInv_congr (fun k b => ?_) h2
      simp only [List.mem_cons]
      constructor
      · rintro ((hs | ⟨rfl, rfl⟩) | ⟨rfl, tup', ht', rfl⟩)
        · exact Or.inl hs
        · exact Or.inr ⟨rfl, tup, Or.inl rfl, rfl⟩
        · exact Or.inr ⟨rfl, tup', Or.inr ht', rfl⟩
      · rintro (hs | ⟨rfl, tup', rfl | ht', rfl⟩)
        · exact Or.inl (Or.inl hs)
        · exact Or.inl (Or.inr ⟨rfl, rfl⟩)
        · exact Or.inr ⟨rfl, tup', ht', rfl⟩

private def CapStBit (nRing iu iv : Nat) (rIdxs : List Nat) (st : List KCol4) (k b : Nat) : Prop :=
  ∃ σ ∈ allPerms4,
    let w := FastTangleExec.code
      (fun s => if hs : s < rIdxs.length then
        (applyPermTuple σ (kcolToFin (getAtC st (rIdxs[s]'hs)))).val else 0) nRing
    isCanonArc nRing w = true ∧ isProperOpenArc nRing w = true ∧ k = w ∧
    b = 4 * (applyPermTuple σ (kcolToFin (getAtC st iu))).val +
        (applyPermTuple σ (kcolToFin (getAtC st iv))).val

private theorem permAgrees_init (σ : Color4 × Color4 × Color4 × Color4) :
    permAgrees σ 4 4 4 4 = true := by
  unfold permAgrees; rfl

private theorem capStBit_step_iff (nRing iu iv : Nat) {rIdxs : List Nat}
    (hr_pos : 0 < nRing) (hr_len : rIdxs.length = nRing) (st : List KCol4) :
    let (arcCode, m0f, m1f, m2f, m3f, usedf) := canonRingPass rIdxs st 0 4 4 4 4 0 0
    arcCode < 2 ^ (2 * nRing) ∧
    ∀ k b,
      (if isProperOpenArc nRing arcCode then
         k = arcCode ∧ ∃ tup ∈ completePerms m0f m1f m2f m3f usedf,
           b = 4 * appPerm4 tup (getAtC st iu) + appPerm4 tup (getAtC st iv)
       else False) ↔ CapStBit nRing iu iv rIdxs st k b := by
  have h0_2 : (0 : Nat) = 2 * 0 := rfl
  have hloop := canonRingPass_loop rIdxs st 0 4 4 4 4 0 0 (by decide) (by decide)
  rw [← h0_2] at hloop
  have hu_pos : 0 < (canonRingPass rIdxs st 0 4 4 4 4 0 0).2.2.2.2.2 := by
    cases rIdxs with
    | nil => simp at hr_len; omega
    | cons idx rest => exact canonRingPass_used_pos idx rest st
  rcases hcp : canonRingPass rIdxs st 0 4 4 4 4 0 0 with ⟨arcCode, m0f, m1f, m2f, m3f, usedf⟩
  rw [hcp] at hloop hu_pos
  dsimp only at hloop hu_pos ⊢
  rcases hloop with ⟨hac_lt, hvf, hcanon⟩
  simp only [Nat.zero_add, hr_len] at hac_lt
  refine ⟨hac_lt, fun k b => ?_⟩
  constructor
  · intro h
    by_cases hprop : isProperOpenArc nRing arcCode = true
    · rw [ite_eq_left hprop] at h
      rcases h with ⟨hk_eq, tup, htup, rfl⟩
      obtain ⟨σ, hσ, hagf, rfl⟩ := (completePerms_iff hu_pos hvf tup).1 htup
      let f : Nat → Nat := fun s =>
        if hs : s < rIdxs.length then (applyPermTuple σ (kcolToFin (getAtC st (rIdxs[s]'hs)))).val else 0
      have hf4 : ∀ s, f s < 4 := fun s => by
        dsimp only [f]; split_ifs with hs
        · exact (applyPermTuple σ _).isLt
        · omega
      let w := FastTangleExec.code f nRing
      have hw_lt : w < 2 ^ (2 * (0 + rIdxs.length)) := by
        simpa [hr_len] using code_lt_pow f hf4 nRing
      have hhigh_w : ∀ s (hs : s < rIdxs.length),
          FastTangleExec.col w (0 + s) = (applyPermTuple σ (kcolToFin (getAtC st (rIdxs[s]'hs)))).val := by
        intro s hs
        rw [Nat.zero_add]
        have hc := col_code_lt f hf4 nRing s (by omega)
        simpa [w, f, hs] using hc
      have hc_spec := hcanon σ hσ (permAgrees_init σ) w hw_lt (fun _ ht => by omega) hhigh_w
      have hw_eq : w = arcCode := hc_spec.2 hagf
      have hcan_w : isCanonArc nRing w = true := by
        unfold isCanonArc FastTangleExec.canon
        rw [beq_iff_eq]
        have hl := hc_spec.1.2 hagf
        dsimp only [idMapAt, ↓reduceIte] at hl
        rw [hr_len] at hl; exact hl
      have hprop_w : isProperOpenArc nRing w = true := by rw [hw_eq]; exact hprop
      refine ⟨σ, hσ, hcan_w, hprop_w, hk_eq.trans hw_eq.symm, ?_⟩
      rw [appPerm4_permToTup hσ, appPerm4_permToTup hσ]
    · rw [ite_eq_right hprop] at h; exact False.elim h
  · rintro ⟨σ, hσ, hcan_w, hprop_w, hk_eq, rfl⟩
    let f : Nat → Nat := fun s =>
      if hs : s < rIdxs.length then (applyPermTuple σ (kcolToFin (getAtC st (rIdxs[s]'hs)))).val else 0
    have hf4 : ∀ s, f s < 4 := fun s => by
      dsimp only [f]; split_ifs with hs
      · exact (applyPermTuple σ _).isLt
      · omega
    let w := FastTangleExec.code f nRing
    have hw_lt : w < 2 ^ (2 * (0 + rIdxs.length)) := by
      simpa [hr_len] using code_lt_pow f hf4 nRing
    have hhigh_w : ∀ s (hs : s < rIdxs.length),
        FastTangleExec.col w (0 + s) = (applyPermTuple σ (kcolToFin (getAtC st (rIdxs[s]'hs)))).val := by
      intro s hs
      rw [Nat.zero_add]
      have hc := col_code_lt f hf4 nRing s (by omega)
      simpa [w, f, hs] using hc
    have hc_spec := hcanon σ hσ (permAgrees_init σ) w hw_lt (fun _ ht => by omega) hhigh_w
    have hloop_eq : FastTangleExec.canonLoop w rIdxs.length 0
        (idMapAt 0 0) (idMapAt 1 0) (idMapAt 2 0) (idMapAt 3 0) 0 0 = w := by
      unfold isCanonArc FastTangleExec.canon at hcan_w
      rw [beq_iff_eq] at hcan_w
      dsimp only [idMapAt, ↓reduceIte]
      rw [hr_len]; exact hcan_w
    have hagf : permAgrees σ m0f m1f m2f m3f = true := hc_spec.1.1 hloop_eq
    have hw_eq : w = arcCode := hc_spec.2 hagf
    have hprop_ac : isProperOpenArc nRing arcCode = true := by
      rw [← hw_eq]; exact hprop_w
    rw [ite_eq_left hprop_ac]
    refine ⟨hk_eq.trans hw_eq, permToTup σ, (completePerms_iff hu_pos hvf _).2 ⟨σ, hσ, hagf, rfl⟩, ?_⟩
    rw [appPerm4_permToTup hσ, appPerm4_permToTup hσ]

private theorem accumCapStates_inv (nRing iu iv : Nat) {rIdxs : List Nat}
    (hr_pos : 0 < nRing) (hr_len : rIdxs.length = nRing) :
    ∀ (sts : List (List KCol4)) (tr : ArcTrie) (S : Nat → Nat → Prop),
      ArcTrieInv (2 * nRing) 0 tr S →
      ArcTrieInv (2 * nRing) 0 (accumCapStates nRing (2 * nRing) iu iv rIdxs sts tr)
        (fun k b => S k b ∨ ∃ st ∈ sts, CapStBit nRing iu iv rIdxs st k b)
  | [], tr, S, hInv => by
      refine ArcTrieInv_congr (fun k b => ?_) hInv
      simp
  | st :: rest, tr, S, hInv => by
      unfold accumCapStates
      have hstep := capStBit_step_iff nRing iu iv hr_pos hr_len st
      rcases hcp : canonRingPass rIdxs st 0 4 4 4 4 0 0 with ⟨arcCode, m0f, m1f, m2f, m3f, usedf⟩
      rw [hcp] at hstep
      rcases hstep with ⟨hac_lt, hiff_st⟩
      by_cases hprop : isProperOpenArc nRing arcCode = true
      · simp only [hprop, ↓reduceIte]
        have h1 := orCapPerms_inv (2 * nRing) arcCode (getAtC st iu) (getAtC st iv) hac_lt
          (completePerms m0f m1f m2f m3f usedf) tr S hInv
        have h2 := accumCapStates_inv nRing iu iv hr_pos hr_len rest _ _ h1
        refine ArcTrieInv_congr (fun k b => ?_) h2
        simp only [List.mem_cons]
        constructor
        · rintro ((hs | hcur) | ⟨st', hst', hb'⟩)
          · exact Or.inl hs
          · have hc : CapStBit nRing iu iv rIdxs st k b := by
              apply (hiff_st k b).1; rw [ite_eq_left hprop]; exact hcur
            exact Or.inr ⟨st, Or.inl rfl, hc⟩
          · exact Or.inr ⟨st', Or.inr hst', hb'⟩
        · rintro (hs | ⟨st', rfl | hst', hb'⟩)
          · exact Or.inl (Or.inl hs)
          · have hc := (hiff_st k b).2 hb'
            rw [ite_eq_left hprop] at hc
            exact Or.inl (Or.inr hc)
          · exact Or.inr ⟨st', hst', hb'⟩
      · simp only [hprop, Bool.false_eq_true, ↓reduceIte]
        have h2 := accumCapStates_inv nRing iu iv hr_pos hr_len rest tr S hInv
        refine ArcTrieInv_congr (fun k b => ?_) h2
        simp only [List.mem_cons]
        constructor
        · rintro (hs | ⟨st', hst', hb'⟩)
          · exact Or.inl hs
          · exact Or.inr ⟨st', Or.inr hst', hb'⟩
        · rintro (hs | ⟨st', rfl | hst', hb'⟩)
          · exact Or.inl hs
          · have hc := (hiff_st k b).2 hb'
            rw [ite_eq_right hprop] at hc
            exact False.elim hc
          · exact Or.inr ⟨st', hst', hb'⟩

private def BimodStBit (nTop nBot iu1 iv1 iu2 iv2 : Nat) (rIdxs : List Nat) (st : List KCol4) (k b : Nat) : Prop :=
  ∃ σ ∈ allPerms4,
    let nTot := nTop + nBot
    let w := FastTangleExec.code
      (fun s => if hs : s < rIdxs.length then
        (applyPermTuple σ (kcolToFin (getAtC st (rIdxs[s]'hs)))).val else 0) nTot
    isCanonArc nTot w = true ∧ isProperBimodPair nTop nBot w = true ∧ k = w ∧
    b = 16 * (4 * (applyPermTuple σ (kcolToFin (getAtC st iu1))).val +
              (applyPermTuple σ (kcolToFin (getAtC st iv1))).val) +
        (4 * (applyPermTuple σ (kcolToFin (getAtC st iu2))).val +
         (applyPermTuple σ (kcolToFin (getAtC st iv2))).val)

private theorem bimodStBit_step_iff (nTop nBot iu1 iv1 iu2 iv2 : Nat) {rIdxs : List Nat}
    (hr_pos : 0 < nTop + nBot) (hr_len : rIdxs.length = nTop + nBot) (st : List KCol4) :
    let (arcCode, m0f, m1f, m2f, m3f, usedf) := canonRingPass rIdxs st 0 4 4 4 4 0 0
    arcCode < 2 ^ (2 * (nTop + nBot)) ∧
    ∀ k b,
      (if isProperBimodPair nTop nBot arcCode then
         k = arcCode ∧ ∃ tup ∈ completePerms m0f m1f m2f m3f usedf,
           b = 16 * (4 * appPerm4 tup (getAtC st iu1) + appPerm4 tup (getAtC st iv1)) +
               (4 * appPerm4 tup (getAtC st iu2) + appPerm4 tup (getAtC st iv2))
       else False) ↔ BimodStBit nTop nBot iu1 iv1 iu2 iv2 rIdxs st k b := by
  have h0_2 : (0 : Nat) = 2 * 0 := rfl
  have hloop := canonRingPass_loop rIdxs st 0 4 4 4 4 0 0 (by decide) (by decide)
  rw [← h0_2] at hloop
  have hu_pos : 0 < (canonRingPass rIdxs st 0 4 4 4 4 0 0).2.2.2.2.2 := by
    cases rIdxs with
    | nil => simp at hr_len; omega
    | cons idx rest => exact canonRingPass_used_pos idx rest st
  rcases hcp : canonRingPass rIdxs st 0 4 4 4 4 0 0 with ⟨arcCode, m0f, m1f, m2f, m3f, usedf⟩
  rw [hcp] at hloop hu_pos
  dsimp only at hloop hu_pos ⊢
  rcases hloop with ⟨hac_lt, hvf, hcanon⟩
  simp only [Nat.zero_add, hr_len] at hac_lt
  refine ⟨hac_lt, fun k b => ?_⟩
  constructor
  · intro h
    by_cases hprop : isProperBimodPair nTop nBot arcCode = true
    · rw [ite_eq_left hprop] at h
      rcases h with ⟨hk_eq, tup, htup, rfl⟩
      obtain ⟨σ, hσ, hagf, rfl⟩ := (completePerms_iff hu_pos hvf tup).1 htup
      let f : Nat → Nat := fun s =>
        if hs : s < rIdxs.length then (applyPermTuple σ (kcolToFin (getAtC st (rIdxs[s]'hs)))).val else 0
      have hf4 : ∀ s, f s < 4 := fun s => by
        dsimp only [f]; split_ifs with hs
        · exact (applyPermTuple σ _).isLt
        · omega
      let w := FastTangleExec.code f (nTop + nBot)
      have hw_lt : w < 2 ^ (2 * (0 + rIdxs.length)) := by
        simpa [hr_len] using code_lt_pow f hf4 (nTop + nBot)
      have hhigh_w : ∀ s (hs : s < rIdxs.length),
          FastTangleExec.col w (0 + s) = (applyPermTuple σ (kcolToFin (getAtC st (rIdxs[s]'hs)))).val := by
        intro s hs
        rw [Nat.zero_add]
        have hc := col_code_lt f hf4 (nTop + nBot) s (by omega)
        simpa [w, f, hs] using hc
      have hc_spec := hcanon σ hσ (permAgrees_init σ) w hw_lt (fun _ ht => by omega) hhigh_w
      have hw_eq : w = arcCode := hc_spec.2 hagf
      have hcan_w : isCanonArc (nTop + nBot) w = true := by
        unfold isCanonArc FastTangleExec.canon
        rw [beq_iff_eq]
        have hl := hc_spec.1.2 hagf
        dsimp only [idMapAt, ↓reduceIte] at hl
        rw [hr_len] at hl; exact hl
      have hprop_w : isProperBimodPair nTop nBot w = true := by rw [hw_eq]; exact hprop
      refine ⟨σ, hσ, hcan_w, hprop_w, hk_eq.trans hw_eq.symm, ?_⟩
      rw [appPerm4_permToTup hσ, appPerm4_permToTup hσ, appPerm4_permToTup hσ, appPerm4_permToTup hσ]
    · rw [ite_eq_right hprop] at h; exact False.elim h
  · rintro ⟨σ, hσ, hcan_w, hprop_w, hk_eq, rfl⟩
    let f : Nat → Nat := fun s =>
      if hs : s < rIdxs.length then (applyPermTuple σ (kcolToFin (getAtC st (rIdxs[s]'hs)))).val else 0
    have hf4 : ∀ s, f s < 4 := fun s => by
      dsimp only [f]; split_ifs with hs
      · exact (applyPermTuple σ _).isLt
      · omega
    let w := FastTangleExec.code f (nTop + nBot)
    have hw_lt : w < 2 ^ (2 * (0 + rIdxs.length)) := by
      simpa [hr_len] using code_lt_pow f hf4 (nTop + nBot)
    have hhigh_w : ∀ s (hs : s < rIdxs.length),
        FastTangleExec.col w (0 + s) = (applyPermTuple σ (kcolToFin (getAtC st (rIdxs[s]'hs)))).val := by
      intro s hs
      rw [Nat.zero_add]
      have hc := col_code_lt f hf4 (nTop + nBot) s (by omega)
      simpa [w, f, hs] using hc
    have hc_spec := hcanon σ hσ (permAgrees_init σ) w hw_lt (fun _ ht => by omega) hhigh_w
    have hloop_eq : FastTangleExec.canonLoop w rIdxs.length 0
        (idMapAt 0 0) (idMapAt 1 0) (idMapAt 2 0) (idMapAt 3 0) 0 0 = w := by
      unfold isCanonArc FastTangleExec.canon at hcan_w
      rw [beq_iff_eq] at hcan_w
      dsimp only [idMapAt, ↓reduceIte]
      rw [hr_len]; exact hcan_w
    have hagf : permAgrees σ m0f m1f m2f m3f = true := hc_spec.1.1 hloop_eq
    have hw_eq : w = arcCode := hc_spec.2 hagf
    have hprop_ac : isProperBimodPair nTop nBot arcCode = true := by
      rw [← hw_eq]; exact hprop_w
    rw [ite_eq_left hprop_ac]
    refine ⟨hk_eq.trans hw_eq, permToTup σ, (completePerms_iff hu_pos hvf _).2 ⟨σ, hσ, hagf, rfl⟩, ?_⟩
    rw [appPerm4_permToTup hσ, appPerm4_permToTup hσ, appPerm4_permToTup hσ, appPerm4_permToTup hσ]

private theorem accumBimodStates_inv (nTop nBot iu1 iv1 iu2 iv2 : Nat) {rIdxs : List Nat}
    (hr_pos : 0 < nTop + nBot) (hr_len : rIdxs.length = nTop + nBot) :
    ∀ (sts : List (List KCol4)) (tr : ArcTrie) (S : Nat → Nat → Prop),
      ArcTrieInv (2 * (nTop + nBot)) 0 tr S →
      ArcTrieInv (2 * (nTop + nBot)) 0
        (accumBimodStates nTop nBot (2 * (nTop + nBot)) iu1 iv1 iu2 iv2 rIdxs sts tr)
        (fun k b => S k b ∨ ∃ st ∈ sts, BimodStBit nTop nBot iu1 iv1 iu2 iv2 rIdxs st k b)
  | [], tr, S, hInv => by
      refine ArcTrieInv_congr (fun k b => ?_) hInv
      simp
  | st :: rest, tr, S, hInv => by
      unfold accumBimodStates
      have hstep := bimodStBit_step_iff nTop nBot iu1 iv1 iu2 iv2 hr_pos hr_len st
      rcases hcp : canonRingPass rIdxs st 0 4 4 4 4 0 0 with ⟨arcCode, m0f, m1f, m2f, m3f, usedf⟩
      rw [hcp] at hstep
      rcases hstep with ⟨hac_lt, hiff_st⟩
      by_cases hprop : isProperBimodPair nTop nBot arcCode = true
      · simp only [hprop, ↓reduceIte]
        have h1 := orBimodPerms_inv (2 * (nTop + nBot)) arcCode
          (getAtC st iu1) (getAtC st iv1) (getAtC st iu2) (getAtC st iv2) hac_lt
          (completePerms m0f m1f m2f m3f usedf) tr S hInv
        have h2 := accumBimodStates_inv nTop nBot iu1 iv1 iu2 iv2 hr_pos hr_len rest _ _ h1
        refine ArcTrieInv_congr (fun k b => ?_) h2
        simp only [List.mem_cons]
        constructor
        · rintro ((hs | hcur) | ⟨st', hst', hb'⟩)
          · exact Or.inl hs
          · have hc : BimodStBit nTop nBot iu1 iv1 iu2 iv2 rIdxs st k b := by
              apply (hiff_st k b).1; rw [ite_eq_left hprop]; exact hcur
            exact Or.inr ⟨st, Or.inl rfl, hc⟩
          · exact Or.inr ⟨st', Or.inr hst', hb'⟩
        · rintro (hs | ⟨st', rfl | hst', hb'⟩)
          · exact Or.inl (Or.inl hs)
          · have hc := (hiff_st k b).2 hb'
            rw [ite_eq_left hprop] at hc
            exact Or.inl (Or.inr hc)
          · exact Or.inr ⟨st', hst', hb'⟩
      · simp only [hprop, Bool.false_eq_true, ↓reduceIte]
        have h2 := accumBimodStates_inv nTop nBot iu1 iv1 iu2 iv2 hr_pos hr_len rest tr S hInv
        refine ArcTrieInv_congr (fun k b => ?_) h2
        simp only [List.mem_cons]
        constructor
        · rintro (hs | ⟨st', hst', hb'⟩)
          · exact Or.inl hs
          · exact Or.inr ⟨st', Or.inr hst', hb'⟩
        · rintro (hs | ⟨st', rfl | hst', hb'⟩)
          · exact Or.inl hs
          · have hc := (hiff_st k b).2 hb'
            rw [ite_eq_right hprop] at hc
            exact False.elim hc
          · exact Or.inr ⟨st', hst', hb'⟩

private theorem insertOrMask_nz {k bit : Nat} (hb : bit ≠ 0) :
    ∀ {tbl : List (Nat × Nat)}, (∀ p ∈ tbl, p.2 ≠ 0) →
      ∀ p ∈ insertOrMask k bit tbl, p.2 ≠ 0
  | [], _, p, hp => by
      simp only [insertOrMask, List.mem_singleton] at hp; subst hp; exact hb
  | (k', m') :: rest, hnz, p, hp => by
      unfold insertOrMask at hp
      split_ifs at hp with hlt heq
      · rcases List.mem_cons.1 hp with rfl | hp'
        · exact hb
        · exact hnz p hp'
      · rcases List.mem_cons.1 hp with rfl | hp'
        · intro h0
          have : m' = 0 ∧ bit = 0 := Nat.or_eq_zero_iff.1 h0
          exact hb this.2
        · exact hnz p (List.mem_cons_of_mem _ hp')
      · rcases List.mem_cons.1 hp with rfl | hp'
        · exact hnz _ List.mem_cons_self
        · exact insertOrMask_nz hb (fun q hq => hnz q (List.mem_cons_of_mem _ hq)) p hp'

private theorem foldl_insertOrMask_nz :
    ∀ (items : List (Nat × Nat)) (tbl : List (Nat × Nat)),
      (∀ p ∈ tbl, p.2 ≠ 0) →
      ∀ p ∈ items.foldl (fun t (k, b) => insertOrMask k (1 <<< b) t) tbl, p.2 ≠ 0
  | [], _, hnz => hnz
  | (_, b) :: rest, _, hnz =>
      foldl_insertOrMask_nz rest _ (insertOrMask_nz (one_shl_ne_zero b) hnz)

private theorem decodeRow16List_go (k : Nat) :
    ∀ (x : Nat), decodeRow16List x k = (List.range k).map (fun p1 => (x >>> (16 * p1)) % 65536) := by
  induction k with
  | zero => intro x; rfl
  | succ k' ih =>
      intro x
      rw [decodeRow16List, ih (x >>> 16), List.range_succ_eq_map]
      simp only [List.map_cons, Nat.mul_zero, Nat.shiftRight_zero, List.map_map]
      congr 1
      apply List.map_congr_left
      intro i _
      dsimp only [Function.comp]
      have hmul : 16 * (i + 1) = 16 + 16 * i := by omega
      rw [hmul, Nat.shiftRight_add]

private theorem decodeRow16List_eq_toList (m256 : Nat) :
    decodeRow16List m256 16 = (decodeRow16 m256).toList := by
  unfold decodeRow16
  rw [decodeRow16List_go 16 m256]
  simp

theorem synthCapFast_eq_pure (nRing : Nat) (pts : List Nat) (p : K3Prog) (vs : List Nat)
    (hr_pos : 0 < nRing)
    (hpts_len : pts.length = 2 + nRing)
    (hpv : progVarsLive p = some vs)
    (hpts_mem : ∀ v ∈ pts, v ∈ vs)
    (hfold :
      let tbl := (capProgItems nRing pts p).foldl (fun t (k, b) => insertOrMask k (1 <<< b) t) []
      List.Pairwise (fun a b => a.1 < b.1) tbl ∧
      (∀ w b, (∃ m, (w, m) ∈ tbl ∧ m.testBit b = true) ↔ (w, b) ∈ capProgItems nRing pts p)) :
    synthCapFast nRing pts p = (synthCapCanonTablePure nRing pts p).toList := by
  obtain ⟨hnd, _, hfst, hlen_st, hmem_fs⟩ := evalFast4_spec p vs hpv
  rcases hev : evalFast4 p with ⟨vs', sts⟩
  have hvs_eq : vs' = vs := by rw [← hfst, hev]
  subst vs'
  obtain ⟨hmap_len, hmap_get⟩ := mapVarIdxs_spec vs pts hnd hpts_mem
  rcases hmv : mapVarIdxs vs pts with _ | ⟨iu, _ | ⟨iv, rIdxs⟩⟩
  · rw [hmv] at hmap_len; simp at hmap_len; omega
  · rw [hmv] at hmap_len; simp at hmap_len; omega
  · have hr_len : rIdxs.length = nRing := by rw [hmv] at hmap_len; simp at hmap_len; omega
    unfold synthCapFast
    rw [hev]; dsimp only; rw [hmv]
    dsimp only
    have hemp : ArcTrieInv (2 * nRing) 0 .empty (fun _ _ => False) := by
      cases hc : 2 * nRing <;> exact fun _ _ h => h
    have hacc := accumCapStates_inv nRing iu iv hr_pos hr_len sts .empty _ hemp
    have hspec := arcTrieToList_spec (2 * nRing) 0
      (accumCapStates nRing (2 * nRing) iu iv rIdxs sts .empty) _ [] hacc
      List.Pairwise.nil (fun _ h => False.elim (List.not_mem_nil h))
    simp only [Nat.zero_mul] at hspec
    rcases hspec with ⟨hpw1, hnz1, hiff1⟩
    unfold synthCapCanonTablePure
    have h_arr : ∀ (xs : List (Nat × Nat)), xs.toArray.toList = xs := fun _ => rfl
    rw [h_arr]
    have hnz2 := foldl_insertOrMask_nz (capProgItems nRing pts p) []
      (fun _ h => False.elim (List.not_mem_nil h))
    refine sorted_nonzero_tbl_ext _ _ hpw1 hfold.1 (fun q hq => (hnz1 q hq).2) hnz2 ?_
    intro w b
    rw [hiff1, hfold.2]
    simp only [false_or, List.not_mem_nil, false_and, exists_false, or_false]
    unfold capProgItems
    simp only [List.mem_flatMap, List.mem_filterMap]
    constructor
    · rintro ⟨st, hst_in, σ, hσ, hcan_w, hprop_w, rfl, rfl⟩
      have hst_ev : st ∈ (evalFast4 p).2 := by simpa [hev] using hst_in
      have hst_len : st.length = vs.length := hlen_st st hst_ev
      have hget0 : (lookupCol (toFS vs st) (pts.getD 0 0)).getD 0 = kcolToFin (getAtC st iu) := by
        rw [getD_eq_getElem pts 0 0 (by omega)]
        have h0 := (hmap_get 0 (by omega)).2 st hst_len
        simpa [hmv] using h0
      have hget1 : (lookupCol (toFS vs st) (pts.getD 1 0)).getD 0 = kcolToFin (getAtC st iv) := by
        rw [getD_eq_getElem pts 1 0 (by omega)]
        have h1 := (hmap_get 1 (by omega)).2 st hst_len
        simpa [hmv] using h1
      have hcode_eq : FastTangleExec.code
          (fun s => (applyPermTuple σ ((lookupCol (toFS vs st) (pts.getD (2 + s) 0)).getD 0)).val) nRing =
          FastTangleExec.code
          (fun s => if hs : s < rIdxs.length then
            (applyPermTuple σ (kcolToFin (getAtC st (rIdxs[s]'hs)))).val else 0) nRing := by
        apply eq_of_col_eq_lt nRing
        · exact code_lt_pow _ (fun _ => (applyPermTuple σ _).isLt) nRing
        · exact code_lt_pow _ (fun s => by split_ifs <;> [exact (applyPermTuple σ _).isLt; omega]) nRing
        · intro s hs
          rw [col_code_lt _ (fun _ => (applyPermTuple σ _).isLt) nRing s hs,
              col_code_lt _ (fun s => by split_ifs <;> [exact (applyPermTuple σ _).isLt; omega]) nRing s hs]
          have hs_r : s < rIdxs.length := by omega
          simp only [hs_r, ↓reduceDIte]
          rw [getD_eq_getElem pts (2 + s) 0 (by omega)]
          have h2s := (hmap_get (2 + s) (by omega)).2 st hst_len
          have hidx_eq : (mapVarIdxs vs pts)[2 + s]'(by omega) = rIdxs[s]'hs_r := by
            have hadd : 2 + s = s + 1 + 1 := by omega
            simp [hmv, hadd]
          rw [hidx_eq] at h2s
          rw [h2s]
      refine ⟨toFS vs st, (hmem_fs _).2 ⟨st, hst_ev, rfl⟩, σ, hσ, ?_⟩
      rw [hcode_eq, hget0, hget1]
      simp [hcan_w, hprop_w]
    · rintro ⟨fs, hfs, σ, hσ, hsome⟩
      obtain ⟨st, hst_ev, rfl⟩ := (hmem_fs fs).1 hfs
      have hst_in : st ∈ sts := by simpa [hev] using hst_ev
      have hst_len : st.length = vs.length := hlen_st st hst_ev
      have hget0 : (lookupCol (toFS vs st) (pts.getD 0 0)).getD 0 = kcolToFin (getAtC st iu) := by
        rw [getD_eq_getElem pts 0 0 (by omega)]
        have h0 := (hmap_get 0 (by omega)).2 st hst_len
        simpa [hmv] using h0
      have hget1 : (lookupCol (toFS vs st) (pts.getD 1 0)).getD 0 = kcolToFin (getAtC st iv) := by
        rw [getD_eq_getElem pts 1 0 (by omega)]
        have h1 := (hmap_get 1 (by omega)).2 st hst_len
        simpa [hmv] using h1
      have hcode_eq : FastTangleExec.code
          (fun s => (applyPermTuple σ ((lookupCol (toFS vs st) (pts.getD (2 + s) 0)).getD 0)).val) nRing =
          FastTangleExec.code
          (fun s => if hs : s < rIdxs.length then
            (applyPermTuple σ (kcolToFin (getAtC st (rIdxs[s]'hs)))).val else 0) nRing := by
        apply eq_of_col_eq_lt nRing
        · exact code_lt_pow _ (fun _ => (applyPermTuple σ _).isLt) nRing
        · exact code_lt_pow _ (fun s => by split_ifs <;> [exact (applyPermTuple σ _).isLt; omega]) nRing
        · intro s hs
          rw [col_code_lt _ (fun _ => (applyPermTuple σ _).isLt) nRing s hs,
              col_code_lt _ (fun s => by split_ifs <;> [exact (applyPermTuple σ _).isLt; omega]) nRing s hs]
          have hs_r : s < rIdxs.length := by omega
          simp only [hs_r, ↓reduceDIte]
          rw [getD_eq_getElem pts (2 + s) 0 (by omega)]
          have h2s := (hmap_get (2 + s) (by omega)).2 st hst_len
          have hidx_eq : (mapVarIdxs vs pts)[2 + s]'(by omega) = rIdxs[s]'hs_r := by
            have hadd : 2 + s = s + 1 + 1 := by omega
            simp [hmv, hadd]
          rw [hidx_eq] at h2s
          rw [h2s]
      rw [hcode_eq, hget0, hget1] at hsome
      split_ifs at hsome with hcond
      simp only [Bool.and_eq_true] at hcond
      rcases Option.some.inj hsome with ⟨rfl, rfl⟩
      exact ⟨st, hst_in, σ, hσ, hcond.1, hcond.2, rfl, rfl⟩

theorem synthBimodFast_eq_pure (nTop nBot : Nat) (pts : List Nat) (p : K3Prog) (vs : List Nat)
    (hr_pos : 0 < nTop + nBot)
    (hpts_len : pts.length = 4 + nTop + nBot)
    (hpv : progVarsLive p = some vs)
    (hpts_mem : ∀ v ∈ pts, v ∈ vs)
    (hfold :
      let tbl := (bimodProgItems nTop nBot pts p).foldl (fun t (k, b) => insertOrMask k (1 <<< b) t) []
      List.Pairwise (fun a b => a.1 < b.1) tbl ∧
      (∀ w b, (∃ m, (w, m) ∈ tbl ∧ m.testBit b = true) ↔ (w, b) ∈ bimodProgItems nTop nBot pts p)) :
    synthBimodFast nTop nBot pts p =
      (synthBimodCanonTablePure nTop nBot pts p).toList.map (fun (k, r) => (k, r.toList)) := by
  obtain ⟨hnd, _, hfst, hlen_st, hmem_fs⟩ := evalFast4_spec p vs hpv
  rcases hev : evalFast4 p with ⟨vs', sts⟩
  have hvs_eq : vs' = vs := by rw [← hfst, hev]
  subst vs'
  obtain ⟨hmap_len, hmap_get⟩ := mapVarIdxs_spec vs pts hnd hpts_mem
  rcases hmv : mapVarIdxs vs pts with _ | ⟨iu1, _ | ⟨iv1, _ | ⟨iu2, _ | ⟨iv2, rIdxs⟩⟩⟩⟩
  · rw [hmv] at hmap_len; simp at hmap_len; omega
  · rw [hmv] at hmap_len; simp at hmap_len; omega
  · rw [hmv] at hmap_len; simp at hmap_len; omega
  · rw [hmv] at hmap_len; simp at hmap_len; omega
  · have hr_len : rIdxs.length = nTop + nBot := by rw [hmv] at hmap_len; simp at hmap_len; omega
    unfold synthBimodFast synthBimodCanonTablePure
    rw [hev]; dsimp only; rw [hmv]
    dsimp only
    rw [List.map_map]
    have hraw_eq :
        arcTrieToList (2 * (nTop + nBot)) 0
          (accumBimodStates nTop nBot (2 * (nTop + nBot)) iu1 iv1 iu2 iv2 rIdxs sts .empty) [] =
        (bimodProgItems nTop nBot pts p).foldl (fun tbl (k, b) => insertOrMask k (1 <<< b) tbl) [] := by
      have hemp : ArcTrieInv (2 * (nTop + nBot)) 0 .empty (fun _ _ => False) := by
        cases hc : 2 * (nTop + nBot) <;> exact fun _ _ h => h
      have hacc := accumBimodStates_inv nTop nBot iu1 iv1 iu2 iv2
        hr_pos hr_len sts .empty _ hemp
      have hspec := arcTrieToList_spec (2 * (nTop + nBot)) 0
        (accumBimodStates nTop nBot (2 * (nTop + nBot)) iu1 iv1 iu2 iv2 rIdxs sts .empty) _ [] hacc
        List.Pairwise.nil (fun _ h => False.elim (List.not_mem_nil h))
      simp only [Nat.zero_mul] at hspec
      rcases hspec with ⟨hpw1, hnz1, hiff1⟩
      have hnz2 := foldl_insertOrMask_nz (bimodProgItems nTop nBot pts p) []
        (fun _ h => False.elim (List.not_mem_nil h))
      refine sorted_nonzero_tbl_ext _ _ hpw1 hfold.1 (fun q hq => (hnz1 q hq).2) hnz2 ?_
      intro w b
      rw [hiff1, hfold.2]
      simp only [false_or, List.not_mem_nil, false_and, exists_false, or_false]
      unfold bimodProgItems
      simp only [List.mem_flatMap, List.mem_filterMap]
      constructor
      · rintro ⟨st, hst_in, σ, hσ, hcan_w, hprop_w, rfl, rfl⟩
        have hst_ev : st ∈ (evalFast4 p).2 := by simpa [hev] using hst_in
        have hst_len : st.length = vs.length := hlen_st st hst_ev
        have hget0 : (lookupCol (toFS vs st) (pts.getD 0 0)).getD 0 = kcolToFin (getAtC st iu1) := by
          rw [getD_eq_getElem pts 0 0 (by omega)]
          simpa [hmv] using (hmap_get 0 (by omega)).2 st hst_len
        have hget1 : (lookupCol (toFS vs st) (pts.getD 1 0)).getD 0 = kcolToFin (getAtC st iv1) := by
          rw [getD_eq_getElem pts 1 0 (by omega)]
          simpa [hmv] using (hmap_get 1 (by omega)).2 st hst_len
        have hget2 : (lookupCol (toFS vs st) (pts.getD 2 0)).getD 0 = kcolToFin (getAtC st iu2) := by
          rw [getD_eq_getElem pts 2 0 (by omega)]
          simpa [hmv] using (hmap_get 2 (by omega)).2 st hst_len
        have hget3 : (lookupCol (toFS vs st) (pts.getD 3 0)).getD 0 = kcolToFin (getAtC st iv2) := by
          rw [getD_eq_getElem pts 3 0 (by omega)]
          simpa [hmv] using (hmap_get 3 (by omega)).2 st hst_len
        have hcode_eq : FastTangleExec.code
            (fun s => (applyPermTuple σ ((lookupCol (toFS vs st) (pts.getD (4 + s) 0)).getD 0)).val) (nTop + nBot) =
            FastTangleExec.code
            (fun s => if hs : s < rIdxs.length then
              (applyPermTuple σ (kcolToFin (getAtC st (rIdxs[s]'hs)))).val else 0) (nTop + nBot) := by
          apply eq_of_col_eq_lt (nTop + nBot)
          · exact code_lt_pow _ (fun _ => (applyPermTuple σ _).isLt) (nTop + nBot)
          · exact code_lt_pow _ (fun s => by split_ifs <;> [exact (applyPermTuple σ _).isLt; omega]) (nTop + nBot)
          · intro s hs
            rw [col_code_lt _ (fun _ => (applyPermTuple σ _).isLt) (nTop + nBot) s hs,
                col_code_lt _ (fun s => by split_ifs <;> [exact (applyPermTuple σ _).isLt; omega]) (nTop + nBot) s hs]
            have hs_r : s < rIdxs.length := by omega
            simp only [hs_r, ↓reduceDIte]
            rw [getD_eq_getElem pts (4 + s) 0 (by omega)]
            have h4s := (hmap_get (4 + s) (by omega)).2 st hst_len
            have hidx_eq : (mapVarIdxs vs pts)[4 + s]'(by omega) = rIdxs[s]'hs_r := by
              have hadd : 4 + s = s + 1 + 1 + 1 + 1 := by omega
              simp [hmv, hadd]
            rw [hidx_eq] at h4s
            rw [h4s]
        refine ⟨toFS vs st, (hmem_fs _).2 ⟨st, hst_ev, rfl⟩, σ, hσ, ?_⟩
        rw [hcode_eq, hget0, hget1, hget2, hget3]
        simp [hcan_w, hprop_w]
      · rintro ⟨fs, hfs, σ, hσ, hsome⟩
        obtain ⟨st, hst_ev, rfl⟩ := (hmem_fs fs).1 hfs
        have hst_in : st ∈ sts := by simpa [hev] using hst_ev
        have hst_len : st.length = vs.length := hlen_st st hst_ev
        have hget0 : (lookupCol (toFS vs st) (pts.getD 0 0)).getD 0 = kcolToFin (getAtC st iu1) := by
          rw [getD_eq_getElem pts 0 0 (by omega)]
          simpa [hmv] using (hmap_get 0 (by omega)).2 st hst_len
        have hget1 : (lookupCol (toFS vs st) (pts.getD 1 0)).getD 0 = kcolToFin (getAtC st iv1) := by
          rw [getD_eq_getElem pts 1 0 (by omega)]
          simpa [hmv] using (hmap_get 1 (by omega)).2 st hst_len
        have hget2 : (lookupCol (toFS vs st) (pts.getD 2 0)).getD 0 = kcolToFin (getAtC st iu2) := by
          rw [getD_eq_getElem pts 2 0 (by omega)]
          simpa [hmv] using (hmap_get 2 (by omega)).2 st hst_len
        have hget3 : (lookupCol (toFS vs st) (pts.getD 3 0)).getD 0 = kcolToFin (getAtC st iv2) := by
          rw [getD_eq_getElem pts 3 0 (by omega)]
          simpa [hmv] using (hmap_get 3 (by omega)).2 st hst_len
        have hcode_eq : FastTangleExec.code
            (fun s => (applyPermTuple σ ((lookupCol (toFS vs st) (pts.getD (4 + s) 0)).getD 0)).val) (nTop + nBot) =
            FastTangleExec.code
            (fun s => if hs : s < rIdxs.length then
              (applyPermTuple σ (kcolToFin (getAtC st (rIdxs[s]'hs)))).val else 0) (nTop + nBot) := by
          apply eq_of_col_eq_lt (nTop + nBot)
          · exact code_lt_pow _ (fun _ => (applyPermTuple σ _).isLt) (nTop + nBot)
          · exact code_lt_pow _ (fun s => by split_ifs <;> [exact (applyPermTuple σ _).isLt; omega]) (nTop + nBot)
          · intro s hs
            rw [col_code_lt _ (fun _ => (applyPermTuple σ _).isLt) (nTop + nBot) s hs,
                col_code_lt _ (fun s => by split_ifs <;> [exact (applyPermTuple σ _).isLt; omega]) (nTop + nBot) s hs]
            have hs_r : s < rIdxs.length := by omega
            simp only [hs_r, ↓reduceDIte]
            rw [getD_eq_getElem pts (4 + s) 0 (by omega)]
            have h4s := (hmap_get (4 + s) (by omega)).2 st hst_len
            have hidx_eq : (mapVarIdxs vs pts)[4 + s]'(by omega) = rIdxs[s]'hs_r := by
              have hadd : 4 + s = s + 1 + 1 + 1 + 1 := by omega
              simp [hmv, hadd]
            rw [hidx_eq] at h4s
            rw [h4s]
        rw [hcode_eq, hget0, hget1, hget2, hget3] at hsome
        split_ifs at hsome with hcond
        simp only [Bool.and_eq_true] at hcond
        rcases Option.some.inj hsome with ⟨rfl, rfl⟩
        exact ⟨st, hst_in, σ, hσ, hcond.1, hcond.2, rfl, rfl⟩
    rw [hraw_eq]
    apply List.map_congr_left
    rintro ⟨k, m256⟩ _
    simp [decodeRow16List_eq_toList]

/-! ### 6. Closing `seedK3_synthesizes_valid_dict79` Purely in the Lean Kernel -/

private def FoldInvLocal (seen : List (Nat × Nat)) (tbl : List (Nat × Nat)) : Prop :=
  List.Pairwise (fun a b => a.1 < b.1) tbl ∧
  (∀ w b, (∃ m, (w, m) ∈ tbl ∧ m.testBit b = true) ↔ (w, b) ∈ seen)

def checkCapPVL : List (Array Nat × K3Prog) → List CapAtomSpec → Bool
  | [], [] => true
  | (pts, p) :: ps, C :: Cs =>
      Nat.blt 0 C.nRing && (pts.toList.length == 2 + C.nRing) &&
      (match progVarsLive p with
       | some vs => pts.toList.all (fun v => vs.contains v)
       | none => false) &&
      checkCapPVL ps Cs
  | _, _ => false

def checkBimodPVL : List (Array Nat × K3Prog) → List BimodAtomSpec → Bool
  | [], [] => true
  | (pts, p) :: ps, M :: Ms =>
      Nat.blt 0 (M.nTop + M.nBot) && (pts.toList.length == 4 + M.nTop + M.nBot) &&
      (match progVarsLive p with
       | some vs => pts.toList.all (fun v => vs.contains v)
       | none => false) &&
      checkBimodPVL ps Ms
  | _, _ => false

set_option maxRecDepth 2000000 in
set_option maxHeartbeats 8000000 in
theorem all79_pvl_ok :
    (checkCapPVL capsL_progs.toList dict79Exec.capsL.toList &&
     checkBimodPVL bimods79_progs.toList dict79Exec.bimods.toList &&
     checkCapPVL capsR_progs.toList dict79Exec.capsR.toList) = true := by decide

theorem checkCapsLM_imp
    (hfold_all : ∀ (items : List (Nat × Nat)),
      let tbl := items.foldl (fun t (k, b) => insertOrMask k (1 <<< b) t) []
      List.Pairwise (fun a b => a.1 < b.1) tbl ∧
      (∀ w b, (∃ m, (w, m) ∈ tbl ∧ m.testBit b = true) ↔ (w, b) ∈ items)) :
    ∀ (ps : List (Array Nat × K3Prog)) (Cs : List CapAtomSpec),
      checkCapPVL ps Cs = true →
      checkCapsLM ps Cs = true →
      ps.length = Cs.length ∧
      ∀ i (hi : i < Cs.length) (hpi : i < ps.length),
        startsFromSeedK3 (ps[i]'hpi).2 = true ∧
        synthCapCanonTablePure (Cs[i]'hi).nRing (ps[i]'hpi).1.toList (ps[i]'hpi).2 =
          (Cs[i]'hi).canonTable
  | [], [], _, _ => ⟨rfl, fun _ hi => nomatch hi⟩
  | [], _ :: _, hpvl, _ => nomatch hpvl
  | _ :: _, [], hpvl, _ => nomatch hpvl
  | (pts, p) :: ps, C :: Cs, hpvl, hchk => by
      unfold checkCapPVL at hpvl
      unfold checkCapsLM at hchk
      simp only [Bool.and_eq_true, Nat.blt_eq, beq_iff_eq] at hpvl hchk
      rcases hpvl with ⟨⟨⟨hr_pos, hpts_len⟩, hpv_opt⟩, hpvl_rest⟩
      rcases hchk with ⟨⟨hseed, htbl_eq⟩, hchk_rest⟩
      cases hpv : progVarsLive p with
      | none => rw [hpv] at hpv_opt; nomatch hpv_opt
      | some vs =>
          rw [hpv] at hpv_opt
          simp only [List.all_eq_true, List.contains_iff_mem] at hpv_opt
          have hpure := synthCapFast_eq_pure C.nRing pts.toList p vs hr_pos hpts_len hpv hpv_opt
            (hfold_all _)
          rw [hpure] at htbl_eq
          have harr_eq : synthCapCanonTablePure C.nRing pts.toList p = C.canonTable :=
            Array.ext' htbl_eq
          have ih := checkCapsLM_imp hfold_all ps Cs hpvl_rest hchk_rest
          refine ⟨by simp [ih.1], fun i hi hpi => ?_⟩
          cases i with
          | zero => exact ⟨hseed, harr_eq⟩
          | succ i' =>
              exact ih.2 i' (by simp at hi; omega) (by simp at hpi; omega)

private theorem map_snd_toList_inj :
    ∀ {l1 l2 : List (Nat × Array Nat)},
      l1.map (fun (k, r) => (k, r.toList)) = l2.map (fun (k, r) => (k, r.toList)) →
      l1 = l2
  | [], [], _ => rfl
  | [], _ :: _, h => nomatch h
  | _ :: _, [], h => nomatch h
  | (k1, r1) :: t1, (k2, r2) :: t2, h => by
      simp only [List.map_cons, List.cons.injEq, Prod.mk.injEq] at h
      rcases h with ⟨⟨rfl, hr⟩, htl⟩
      rw [Array.ext' hr, map_snd_toList_inj htl]

theorem checkBimodsM_imp
    (hfold_all : ∀ (items : List (Nat × Nat)),
      let tbl := items.foldl (fun t (k, b) => insertOrMask k (1 <<< b) t) []
      List.Pairwise (fun a b => a.1 < b.1) tbl ∧
      (∀ w b, (∃ m, (w, m) ∈ tbl ∧ m.testBit b = true) ↔ (w, b) ∈ items)) :
    ∀ (ps : List (Array Nat × K3Prog)) (Ms : List BimodAtomSpec),
      checkBimodPVL ps Ms = true →
      checkBimodsM ps Ms = true →
      ps.length = Ms.length ∧
      ∀ i (hi : i < Ms.length) (hpi : i < ps.length),
        startsFromSeedK3 (ps[i]'hpi).2 = true ∧
        synthBimodCanonTablePure (Ms[i]'hi).nTop (Ms[i]'hi).nBot (ps[i]'hpi).1.toList (ps[i]'hpi).2 =
          (Ms[i]'hi).canonTable
  | [], [], _, _ => ⟨rfl, fun _ hi => nomatch hi⟩
  | [], _ :: _, hpvl, _ => nomatch hpvl
  | _ :: _, [], hpvl, _ => nomatch hpvl
  | (pts, p) :: ps, M :: Ms, hpvl, hchk => by
      unfold checkBimodPVL at hpvl
      unfold checkBimodsM at hchk
      simp only [Bool.and_eq_true, Nat.blt_eq, beq_iff_eq] at hpvl hchk
      rcases hpvl with ⟨⟨⟨hr_pos, hpts_len⟩, hpv_opt⟩, hpvl_rest⟩
      rcases hchk with ⟨⟨hseed, htbl_eq⟩, hchk_rest⟩
      cases hpv : progVarsLive p with
      | none => rw [hpv] at hpv_opt; nomatch hpv_opt
      | some vs =>
          rw [hpv] at hpv_opt
          simp only [List.all_eq_true, List.contains_iff_mem] at hpv_opt
          have hpure := synthBimodFast_eq_pure M.nTop M.nBot pts.toList p vs hr_pos hpts_len hpv hpv_opt
            (hfold_all _)
          rw [hpure] at htbl_eq
          have harr_eq : synthBimodCanonTablePure M.nTop M.nBot pts.toList p = M.canonTable :=
            Array.ext' (map_snd_toList_inj htbl_eq)
          have ih := checkBimodsM_imp hfold_all ps Ms hpvl_rest hchk_rest
          refine ⟨by simp [ih.1], fun i hi hpi => ?_⟩
          cases i with
          | zero => exact ⟨hseed, harr_eq⟩
          | succ i' =>
              exact ih.2 i' (by simp at hi; omega) (by simp at hpi; omega)

end PureSynthBridge

/-- **Pure-Kernel Forward Table Equality Theorem (`0` `native_decide` axioms)**:
Proves deductively from `K3SynthPure79.{capsL6_synth_ok, bimods42_synth_ok, capsR31_synth_ok}`
(`by decide +kernel`) that `synthDict79FromSeedK3` matches `dict79Exec` bit-for-bit across all `79` tables. -/
theorem seedK3_synthesizes_valid_dict79 :
    (checkAll79FromSeedK3 && decide (dict79Exec = synthDict79FromSeedK3)) = true := by
  have hfold_all : ∀ (items : List (Nat × Nat)),
      let tbl := items.foldl (fun t (k, b) => insertOrMask k (1 <<< b) t) []
      List.Pairwise (fun a b => a.1 < b.1) tbl ∧
      (∀ w b, (∃ m, (w, m) ∈ tbl ∧ m.testBit b = true) ↔ (w, b) ∈ items) := by
    intro items
    obtain ⟨hpw, hiff, hex⟩ := foldMaskTbl_spec items
    refine ⟨hpw, fun w b => ⟨?_, ?_⟩⟩
    · rintro ⟨m, hm, hb⟩; exact (hiff w m b hm).1 hb
    · intro hmem; obtain ⟨m, hm⟩ := hex w b hmem; exact ⟨m, hm, (hiff w m b hm).2 hmem⟩
  have hpvl := PureSynthBridge.all79_pvl_ok
  simp only [Bool.and_eq_true] at hpvl
  rcases hpvl with ⟨⟨hpvlL, hpvlM⟩, hpvlR⟩
  have ⟨_, hspecL⟩ := PureSynthBridge.checkCapsLM_imp hfold_all _ _ hpvlL K3SynthPure79.capsL6_synth_ok
  have ⟨_, hspecM⟩ := PureSynthBridge.checkBimodsM_imp hfold_all _ _ hpvlM K3SynthPure79.bimods42_synth_ok
  have ⟨_, hspecR⟩ := PureSynthBridge.checkCapsLM_imp hfold_all _ _ hpvlR K3SynthPure79.capsR31_synth_ok
  have hAll := all79_progs_cover_atom_graphs
  unfold checkAll79ProgCover at hAll
  simp only [Bool.and_eq_true, beq_iff_eq] at hAll
  rcases hAll with ⟨⟨⟨⟨⟨⟨⟨⟨hcL_sz, hpL_sz⟩, hb_sz⟩, hpM_sz⟩, hcR_sz⟩, hpR_sz⟩, _⟩, _⟩, _⟩
  have hcL_arr : dict79Exec.capsL.size = 6 := by simpa using hcL_sz
  have hpL_arr : capsL_progs.size = 6 := by simpa using hpL_sz
  have hb_arr : dict79Exec.bimods.size = 42 := by simpa using hb_sz
  have hpM_arr : bimods79_progs.size = 42 := by simpa using hpM_sz
  have hcR_arr : dict79Exec.capsR.size = 31 := by simpa using hcR_sz
  have hpR_arr : capsR_progs.size = 31 := by simpa using hpR_sz
  have hitemL : ∀ i (_ : i < 6),
      startsFromSeedK3 (capsL_progs[i]'(by omega)).2 = true ∧
      synthCapCanonTablePure (dict79Exec.capsL[i]'(by omega)).nRing
        (capsL_progs[i]'(by omega)).1.toList (capsL_progs[i]'(by omega)).2 =
        (dict79Exec.capsL[i]'(by omega)).canonTable := by
    intro i hi
    exact hspecL i (by simp [hcL_arr]; omega) (by simp [hpL_arr]; omega)
  have hitemM : ∀ i (_ : i < 42),
      startsFromSeedK3 (bimods79_progs[i]'(by omega)).2 = true ∧
      synthBimodCanonTablePure (dict79Exec.bimods[i]'(by omega)).nTop
        (dict79Exec.bimods[i]'(by omega)).nBot
        (bimods79_progs[i]'(by omega)).1.toList (bimods79_progs[i]'(by omega)).2 =
        (dict79Exec.bimods[i]'(by omega)).canonTable := by
    intro i hi
    exact hspecM i (by simp [hb_arr]; omega) (by simp [hpM_arr]; omega)
  have hitemR : ∀ i (_ : i < 31),
      startsFromSeedK3 (capsR_progs[i]'(by omega)).2 = true ∧
      synthCapCanonTablePure (dict79Exec.capsR[i]'(by omega)).nRing
        (capsR_progs[i]'(by omega)).1.toList (capsR_progs[i]'(by omega)).2 =
        (dict79Exec.capsR[i]'(by omega)).canonTable := by
    intro i hi
    exact hspecR i (by simp [hcR_arr]; omega) (by simp [hpR_arr]; omega)
  have hchk79 : checkAll79FromSeedK3 = true := by
    unfold checkAll79FromSeedK3 checkCapsLSynth checkBimods42Synth checkCapsRSynth
    simp only [Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true, List.mem_range, beq_iff_eq]
    refine ⟨⟨⟨⟨hpL_arr, hcL_arr⟩, fun i hi => ?_⟩, ⟨⟨hpM_arr, hb_arr⟩, fun i hi => ?_⟩⟩,
      ⟨⟨hpR_arr, hcR_arr⟩, fun i hi => ?_⟩⟩
    · rw [getElem!_pos _ i (by omega), getElem!_pos _ i (by omega)]
      exact hitemL i hi
    · rw [getElem!_pos _ i (by omega), getElem!_pos _ i (by omega)]
      exact hitemM i hi
    · rw [getElem!_pos _ i (by omega), getElem!_pos _ i (by omega)]
      exact hitemR i hi
  have hdict_eq : dict79Exec = synthDict79FromSeedK3 := by
    have hL_eq : dict79Exec.capsL = synthDict79FromSeedK3.capsL := by
      apply Array.ext
      · simp [synthDict79FromSeedK3, hcL_arr]
      · intro i hi1 hi2
        obtain ⟨hs, ht⟩ := hitemL i (by omega)
        simp only [synthDict79FromSeedK3, Array.getElem_map, Array.getElem_range]
        rw [getElem!_pos _ i (by omega), getElem!_pos _ i (by omega)]
        rw [ite_eq_left hs, ht]
    have hM_eq : dict79Exec.bimods = synthDict79FromSeedK3.bimods := by
      apply Array.ext
      · simp [synthDict79FromSeedK3, hb_arr]
      · intro i hi1 hi2
        obtain ⟨hs, ht⟩ := hitemM i (by omega)
        simp only [synthDict79FromSeedK3, Array.getElem_map, Array.getElem_range]
        rw [getElem!_pos _ i (by omega), getElem!_pos _ i (by omega)]
        rw [ite_eq_left hs, ht]
    have hR_eq : dict79Exec.capsR = synthDict79FromSeedK3.capsR := by
      apply Array.ext
      · simp [synthDict79FromSeedK3, hcR_arr]
      · intro i hi1 hi2
        obtain ⟨hs, ht⟩ := hitemR i (by omega)
        simp only [synthDict79FromSeedK3, Array.getElem_map, Array.getElem_range]
        rw [getElem!_pos _ i (by omega), getElem!_pos _ i (by omega)]
        rw [ite_eq_left hs, ht]
    cases hd : dict79Exec with
    | mk cL bM cR =>
        have h1 : cL = synthDict79FromSeedK3.capsL := by simpa [hd] using hL_eq
        have h2 : bM = synthDict79FromSeedK3.bimods := by simpa [hd] using hM_eq
        have h3 : cR = synthDict79FromSeedK3.capsR := by simpa [hd] using hR_eq
        subst h1 h2 h3
        rfl
  simp [hchk79, hdict_eq]

theorem dict79Exec_all79_synthesized_from_seedK3 :
    checkAll79FromSeedK3 = true :=
  bool_and_left seedK3_synthesizes_valid_dict79

theorem dict79Exec_eq_synthDict79FromSeedK3 :
    dict79Exec = synthDict79FromSeedK3 :=
  of_decide_eq_true (bool_and_right seedK3_synthesizes_valid_dict79)

theorem dict79Exec_valid_from_seedK3 :
    FastTangleExec.checkPrimeDictValid dict79Exec = true := by
  rw [dict79Exec_eq_synthDict79FromSeedK3]
  exact synthDict79_valid_from_seedK3

end K3SynthDict79
