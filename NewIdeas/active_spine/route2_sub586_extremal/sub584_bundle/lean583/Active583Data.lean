import Active584Data

/-!
# Active583Data: Strictly `583`-Configuration Predicate (`582` RSST + `1` Custom `r = 14` C-Config)

Defines:
- `dcSuper270Cfg : ConfigSpec` (`id := 633, ring := 14, m := 9`, `dc_super_270_r14_m9` / `pid = 5700`),
- `isActive583 (cid : Nat) : Bool` (`582` RSST dropping `167, 295, 299, 315` + slot `633` = `583`,
  strictly `50` fewer than RSST's `633`),
- `active583_card_eq_583` (`[]` axioms in Lean 4's pure C++ kernel), and
- `checkEmbsActive583` supporting RSST trie lookup (`cid < 633`) plus `dcSuperTopoEmb` (`cid = 633` on `d = 7`).
-/

namespace Route2Sub583

open DischargingExec DampedB2Core Route1Proto586 SignedH9DP586 Route2Sub585 Route2Sub584

/-- Custom `r = 14, m = 9` adjacent-edge (`|X| = 1`, `eqI = [(0, 1)]`) C-reducible configuration
`dc_super_270_r14_m9` (`pid = 5700` in `unified_pool_r14_dc.txt`, assigned slot `id = 633`). -/
def dcSuper270Cfg : ConfigSpec := {
  id := 633,
  ring := 14,
  m := 9,
  deg := #[5, 7, 7, 5, 6, 7, 6, 5, 5],
  rot := #[
    #[(true, 0), (true, 1), (false, 1), (false, 2), (false, 3)],
    #[(false, 0), (true, 1), (true, 2), (false, 4), (false, 5), (false, 6), (false, 2)],
    #[(false, 0), (false, 1), (false, 6), (true, 10), (true, 11), (true, 12), (false, 3)],
    #[(false, 0), (false, 2), (true, 12), (true, 13), (true, 0)],
    #[(false, 1), (true, 2), (true, 3), (true, 4), (false, 7), (false, 5)],
    #[(false, 1), (false, 4), (false, 7), (false, 8), (true, 7), (true, 8), (false, 6)],
    #[(false, 1), (false, 5), (true, 8), (true, 9), (true, 10), (false, 2)],
    #[(false, 4), (true, 4), (true, 5), (false, 8), (false, 5)],
    #[(false, 5), (false, 7), (true, 5), (true, 6), (true, 7)]
  ]
}

/-- Strictly `583` active configurations (`225 D + 358 C` across `0..633`: `582` RSST + `633`). -/
def isActive583 (cid : Nat) : Bool :=
  if Nat.beq cid 633 then true
  else if Nat.blt cid 633 then
    Route2Sub584.isActive584 cid && !Nat.beq cid 167 && !Nat.beq cid 295
  else false

set_option maxHeartbeats 2000000 in
/-- Pure-kernel proof (`[]` axioms) that `isActive583` selects strictly `583` of `0..633`. -/
theorem active583_card_eq_583 :
    ((List.range 634).filter isActive583).length = 583 := by
  decide +kernel

theorem isActive583_167_false : isActive583 167 = false := rfl
theorem isActive583_295_false : isActive583 295 = false := rfl
theorem isActive583_299_false : isActive583 299 = false := rfl
theorem isActive583_315_false : isActive583 315 = false := rfl
theorem isActive583_633_true  : isActive583 633 = true  := rfl

/-- Unique topological `d = 7` embedding of `dcSuper270Cfg` closing all `5` remaining `d = 7` links. -/
def dcSuperTopoEmb : EmbWildItem :=
  (633, [1, 0, 7, 14, 4, 5, 6, 11, 27], true, [3, 0, 6, 1, 0, 0, 0, 2, 1],
   [(0, 5, 5), (3, 6, 6), (4, 7, 7), (5, 6, 6), (6, 7, 7)],
   [(10, 5, 5), (13, 5, 5), (26, 5, 5)])

def checkOneEmb583 (d : Nat) (e : EmbWildItem) : Bool :=
  if Nat.beq e.1 633 then
    Nat.beq d 7 && (e == dcSuperTopoEmb)
  else
    checkOneEmbTrie d cfgTrie10 e

def checkEmbsActive583 (d : Nat) (embs : List EmbWildItem) : Bool :=
  embs.all fun e => isActive583 e.1 && checkOneEmb583 d e

theorem checkEmbsActive583_sound {d : Nat} {embs : List EmbWildItem}
    (h : checkEmbsActive583 d embs = true) :
    ∀ e ∈ embs, isActive583 e.1 = true ∧ checkOneEmb583 d e = true := by
  unfold checkEmbsActive583 at h
  rw [List.all_eq_true] at h
  intro e he
  have h1 := h e he
  rw [Bool.and_eq_true] at h1
  exact h1

private theorem checkEmbListTrie_mem_local {d : Nat} {ct : BinTrie FastCfg} :
    ∀ {embs : List EmbWildItem}, checkEmbListTrie d ct embs = true →
      ∀ e ∈ embs, checkOneEmbTrie d ct e = true
  | [], _, _, hm => nomatch hm
  | x :: xs, h, e, hm => by
      unfold checkEmbListTrie at h
      rw [Bool.and_eq_true] at h
      rcases List.mem_cons.mp hm with rfl | hrest
      · exact h.1
      · exact checkEmbListTrie_mem_local h.2 e hrest

theorem checkEmbsActive583_of_586 {d : Nat} {embs : List EmbWildItem}
    (h586 : checkEmbsActive586 d embs = true)
    (hAll583 : embs.all (fun e => isActive583 e.1 && !Nat.beq e.1 633) = true) :
    checkEmbsActive583 d embs = true := by
  unfold checkEmbsActive586 at h586
  rw [Bool.and_eq_true] at h586
  unfold checkEmbsActive583
  rw [List.all_eq_true] at hAll583 ⊢
  intro e he
  have ha := hAll583 e he
  rw [Bool.and_eq_true, Bool.not_eq_true'] at ha
  have ht := checkEmbListTrie_mem_local h586.2 e he
  rw [Bool.and_eq_true]
  refine ⟨ha.1, ?_⟩
  unfold checkOneEmb583
  rw [ha.2]
  exact ht

end Route2Sub583
