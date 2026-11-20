import K3SynthExec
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

/-- **Forward Table Equality Certificate (Zero `checkPrimeDictValid` Backtracking)**:
Verifies only that `synthDict79FromSeedK3` matches `dict79Exec` bit-for-bit across all `79` tables. -/
theorem seedK3_synthesizes_valid_dict79 :
    (checkAll79FromSeedK3 && decide (dict79Exec = synthDict79FromSeedK3)) = true := by
  native_decide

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
