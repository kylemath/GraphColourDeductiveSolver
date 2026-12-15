import PureCerts586_00
import PureCerts586_01
import PureCerts586_02
import PureCerts584_03
import PureCerts586_04
import PureCerts586_05
import PureCerts586_06
import PureCerts586_07
import PureCerts586_08
import PureCerts583_09
import PureCerts586_10
import PureCerts586_11
import PureCerts586_12
import PureCerts586_13
import PureCerts586_14
import PureCerts583_15
import PureCerts586_16
import PureCerts586_17
import PureCerts586_18
import PureCerts585_19
import PureCerts586_20
import PureCerts586_21
import PureCerts586_22
import PureCerts586_23
import PureCerts586_24
import PureCerts586_25
import PureCerts586_26
import PureCerts586_27
import PureCerts586_28
import PureCerts586_29
import PureCerts586_30
import PureCerts586_31
import PureCerts583_633
import Active583Data

/-!
# FastTangleCerts583: Aggregated Pure-Kernel `583`-Configuration Certificate Theorem

Combines the `28` untouched active shards (`PureCerts586_*`), `PureCerts585_19` (`299` removed),
`PureCerts584_03` (`315` removed), `PureCerts583_09` (`167` removed), `PureCerts583_15` (`295` removed),
and `PureCerts583_633` (`dcSuper270Cfg` at `cid = 633`) into `allSpecs583_ok : ∀ s ∈ allSpecs583, checkSpec s = true`
with ZERO `native_decide`, ZERO `sorry`, and ZERO references to `167, 295, 299, 315`, or `633` proof constants.
-/

namespace FastTangleCerts583
open FastTangleData633 PureCerts586 PureCerts585 PureCerts584 PureCerts583 Route2Sub583

set_option maxRecDepth 2000000

def getSpec583 (cid : Nat) : SpecEntry :=
  if Nat.beq cid 633 then dcSuperSpec else getSpec cid

/-- The `583` active configuration IDs in canonical increasing order (`582` RSST + `633`). -/
def activeIds583 : List Nat :=
  (List.range 634).filter isActive583

/-- The `583` active configuration & contraction specifications (`225 D + 358 C`). -/
def allSpecs583 : List SpecEntry :=
  activeIds583.map getSpec583

private def coveredRsstIds582 : List Nat :=
  PureCerts586.shardIds586_00 ++
  PureCerts586.shardIds586_01 ++
  PureCerts586.shardIds586_02 ++
  PureCerts584.shardIds584_03 ++
  PureCerts586.shardIds586_04 ++
  PureCerts586.shardIds586_05 ++
  PureCerts586.shardIds586_06 ++
  PureCerts586.shardIds586_07 ++
  PureCerts586.shardIds586_08 ++
  PureCerts583.shardIds583_09 ++
  PureCerts586.shardIds586_10 ++
  PureCerts586.shardIds586_11 ++
  PureCerts586.shardIds586_12 ++
  PureCerts586.shardIds586_13 ++
  PureCerts586.shardIds586_14 ++
  PureCerts583.shardIds583_15 ++
  PureCerts586.shardIds586_16 ++
  PureCerts586.shardIds586_17 ++
  PureCerts586.shardIds586_18 ++
  PureCerts585.shardIds585_19 ++
  PureCerts586.shardIds586_20 ++
  PureCerts586.shardIds586_21 ++
  PureCerts586.shardIds586_22 ++
  PureCerts586.shardIds586_23 ++
  PureCerts586.shardIds586_24 ++
  PureCerts586.shardIds586_25 ++
  PureCerts586.shardIds586_26 ++
  PureCerts586.shardIds586_27 ++
  PureCerts586.shardIds586_28 ++
  PureCerts586.shardIds586_29 ++
  PureCerts586.shardIds586_30 ++
  PureCerts586.shardIds586_31

private theorem checkIds_mem {ids : List Nat} (h : checkIds ids = true) {cid : Nat}
    (hm : cid ∈ ids) : checkSpec (getSpec cid) = true := by
  unfold checkIds at h
  exact List.all_eq_true.mp h cid hm

private theorem coveredRsstIds582_ok : checkIds coveredRsstIds582 = true :=
  checkIds_append (checkIds_append (checkIds_append (checkIds_append (checkIds_append (checkIds_append (checkIds_append (checkIds_append (checkIds_append (checkIds_append (checkIds_append (checkIds_append (checkIds_append (checkIds_append (checkIds_append (checkIds_append (checkIds_append (checkIds_append (checkIds_append (checkIds_append (checkIds_append (checkIds_append (checkIds_append (checkIds_append (checkIds_append (checkIds_append (checkIds_append (checkIds_append (checkIds_append (checkIds_append (checkIds_append ((shard586_00_ok)) shard586_01_ok) shard586_02_ok) shard584_03_ok) shard586_04_ok) shard586_05_ok) shard586_06_ok) shard586_07_ok) shard586_08_ok) shard583_09_ok) shard586_10_ok) shard586_11_ok) shard586_12_ok) shard586_13_ok) shard586_14_ok) shard583_15_ok) shard586_16_ok) shard586_17_ok) shard586_18_ok) shard585_19_ok) shard586_20_ok) shard586_21_ok) shard586_22_ok) shard586_23_ok) shard586_24_ok) shard586_25_ok) shard586_26_ok) shard586_27_ok) shard586_28_ok) shard586_29_ok) shard586_30_ok) shard586_31_ok

private def hasNat (x : Nat) : List Nat → Bool
  | [] => false
  | y :: ys => if Nat.beq x y then true else hasNat x ys

private theorem mem_of_hasNat {x : Nat} : ∀ {xs : List Nat}, hasNat x xs = true → x ∈ xs
  | [], h => nomatch h
  | y :: ys, h => by
      unfold hasNat at h
      split at h
      · rename_i heq
        exact (Nat.eq_of_beq_eq_true heq) ▸ List.mem_cons_self
      · exact List.mem_cons_of_mem _ (mem_of_hasNat h)

private theorem all_active582_rsst_covered :
    ((List.range 633).filter isActive583).all (fun i => hasNat i coveredRsstIds582) = true := by
  decide +kernel

theorem checkSpec_getSpec583_of_mem_activeIds583 {i : Nat} (hi : i ∈ activeIds583) :
    checkSpec (getSpec583 i) = true := by
  unfold activeIds583 at hi
  rw [List.mem_filter, List.mem_range] at hi
  unfold getSpec583
  by_cases h633 : i = 633
  · subst h633
    simp only [Nat.beq_refl, ite_true]
    exact dcSuper_ccert_ok
  · have hbeqF : Nat.beq i 633 = false := Bool.eq_false_iff.mpr fun hc => h633 (Nat.eq_of_beq_eq_true hc)
    simp only [hbeqF, Bool.false_eq_true, ite_false]
    have hlt : i < 633 := by omega
    have hmem582 : i ∈ (List.range 633).filter isActive583 :=
      List.mem_filter.mpr ⟨List.mem_range.mpr hlt, hi.2⟩
    exact checkIds_mem coveredRsstIds582_ok
      (mem_of_hasNat (List.all_eq_true.mp all_active582_rsst_covered i hmem582))

theorem allSpecs583_ok : ∀ s ∈ allSpecs583, checkSpec s = true := by
  intro s hs
  unfold allSpecs583 at hs
  rw [List.mem_map] at hs
  obtain ⟨i, hi, rfl⟩ := hs
  exact checkSpec_getSpec583_of_mem_activeIds583 hi

end FastTangleCerts583
