import Active585Data

/-!
# Active584Data: Strictly `584`-Configuration Predicate (`584 ⊂ 585 ⊂ 586 ⊂ 633`, Dropping `299, 315`)

Defines `isActive584 (cid : Nat) : Bool := Route2Sub585.isActive585 cid && !Nat.beq cid 315`,
excluding all `49` dropped RSST configurations (`47` from Route 1 plus `cid = 299` / `496.22803`
and `cid = 315` / `1328.1032`), and proves `active584_card_eq_584` in Lean 4's pure C++ kernel
(`0` axioms).
-/

namespace Route2Sub584

open DampedB2Core Route1Proto586 SignedH9DP586 Route2Sub585

/-- Strictly `584` active RSST configurations (`226 D + 358 C`, `49` dropped = `false`). -/
def isActive584 (cid : Nat) : Bool :=
  Route2Sub585.isActive585 cid && !Nat.beq cid 315

set_option maxHeartbeats 2000000 in
/-- Pure-kernel proof (`[]` axioms) that `isActive584` selects strictly `584` of `0..632`. -/
theorem active584_card_eq_584 :
    ((List.range 633).filter isActive584).length = 584 := by
  decide +kernel

theorem isActive584_299_false : isActive584 299 = false := rfl
theorem isActive584_315_false : isActive584 315 = false := rfl

theorem isActive585_of_isActive584 {cid : Nat} (h : isActive584 cid = true) :
    Route2Sub585.isActive585 cid = true := by
  unfold isActive584 at h
  rw [Bool.and_eq_true] at h
  exact h.1

theorem isActive586_of_isActive584 {cid : Nat} (h : isActive584 cid = true) :
    Route1Proto586.isActive586 cid = true :=
  Route2Sub585.isActive586_of_isActive585 (isActive585_of_isActive584 h)

def checkEmbsActive584 (d : Nat) (embs : List EmbWildItem) : Bool :=
  embs.all (fun e => isActive584 e.1) && checkEmbListTrie d cfgTrie10 embs

theorem checkEmbsActive584_sound {d : Nat} {embs : List EmbWildItem}
    (h : checkEmbsActive584 d embs = true) :
    (∀ e ∈ embs, isActive584 e.1 = true) ∧ checkEmbListTrie d cfgTrie10 embs = true := by
  unfold checkEmbsActive584 at h
  rw [Bool.and_eq_true, List.all_eq_true] at h
  exact h

theorem checkEmbsActive584_of_586 {d : Nat} {embs : List EmbWildItem}
    (h586 : checkEmbsActive586 d embs = true)
    (hAll584 : embs.all (fun e => isActive584 e.1) = true) :
    checkEmbsActive584 d embs = true := by
  unfold checkEmbsActive586 at h586
  unfold checkEmbsActive584
  rw [Bool.and_eq_true] at h586 ⊢
  exact ⟨hAll584, h586.2⟩

end Route2Sub584
