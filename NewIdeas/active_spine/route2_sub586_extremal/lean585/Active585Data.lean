import SignedH9DP586

/-!
# Active585Data: Strictly `585`-Configuration Predicate (`585 ⊂ 586 ⊂ 633`, Dropping `cid = 299`)

Defines `isActive585 (cid : Nat) : Bool := Route1Proto586.isActive586 cid && !Nat.beq cid 299`,
excluding all `48` dropped RSST configurations (`47` from Route 1 plus `cid = 299` / `496.22803`),
and proves `active585_card_eq_585` in Lean 4's pure C++ kernel (`0` axioms).
-/

namespace Route2Sub585

open DampedB2Core Route1Proto586 SignedH9DP586

/-- Strictly `585` active RSST configurations (`227 D + 358 C`, `48` dropped = `false`). -/
def isActive585 (cid : Nat) : Bool :=
  Route1Proto586.isActive586 cid && !Nat.beq cid 299

set_option maxHeartbeats 2000000 in
/-- Pure-kernel proof (`[]` axioms) that `isActive585` selects strictly `585` of `0..632`. -/
theorem active585_card_eq_585 :
    ((List.range 633).filter isActive585).length = 585 := by
  decide +kernel

theorem isActive585_299_false : isActive585 299 = false := rfl

theorem isActive586_of_isActive585 {cid : Nat} (h : isActive585 cid = true) :
    Route1Proto586.isActive586 cid = true := by
  unfold isActive585 at h
  rw [Bool.and_eq_true] at h
  exact h.1

def checkEmbsActive585 (d : Nat) (embs : List EmbWildItem) : Bool :=
  embs.all (fun e => isActive585 e.1) && checkEmbListTrie d cfgTrie10 embs

theorem checkEmbsActive585_sound {d : Nat} {embs : List EmbWildItem}
    (h : checkEmbsActive585 d embs = true) :
    (∀ e ∈ embs, isActive585 e.1 = true) ∧ checkEmbListTrie d cfgTrie10 embs = true := by
  unfold checkEmbsActive585 at h
  rw [Bool.and_eq_true, List.all_eq_true] at h
  exact h

theorem checkEmbsActive585_of_586 {d : Nat} {embs : List EmbWildItem}
    (h586 : checkEmbsActive586 d embs = true)
    (hAll585 : embs.all (fun e => isActive585 e.1) = true) :
    checkEmbsActive585 d embs = true := by
  unfold checkEmbsActive586 at h586
  unfold checkEmbsActive585
  rw [Bool.and_eq_true] at h586 ⊢
  exact ⟨hAll585, h586.2⟩

end Route2Sub585
