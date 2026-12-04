import PureCerts586_00
import PureCerts586_01
import PureCerts586_02
import PureCerts584_03
import PureCerts586_04
import PureCerts586_05
import PureCerts586_06
import PureCerts586_07
import PureCerts586_08
import PureCerts586_09
import PureCerts586_10
import PureCerts586_11
import PureCerts586_12
import PureCerts586_13
import PureCerts586_14
import PureCerts586_15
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
import Active584Data

/-!
# FastTangleCerts584: Aggregated Pure-Kernel `584`-Configuration Certificate Theorem

Combines the `30` untouched active shards (`PureCerts586_00..02, 04..18, 20..31`) plus
`PureCerts584_03` (`cid = 315` removed — `PureCerts586_03` is NOT imported!) and
`PureCerts585_19` (`cid = 299` removed — `PureCerts586_19` is NOT imported!) into
`allSpecs584_ok : ∀ s ∈ allSpecs584, checkSpec s = true` with ZERO `native_decide`, ZERO `sorry`,
and ZERO references to `299`, `315`, or `633` proof constants.
-/

namespace FastTangleCerts584
open FastTangleData633 PureCerts586 PureCerts585 PureCerts584 Route2Sub584

set_option maxRecDepth 2000000

/-- The `584` active configuration IDs in canonical increasing order (`49` dropped excluded). -/
def activeIds584 : List Nat :=
  (List.range 633).filter isActive584

/-- The `584` active RSST configuration & contraction specifications (`226 D + 358 C`). -/
def allSpecs584 : List SpecEntry :=
  activeIds584.map getSpec

private theorem getSpec_pid_eq :
    (List.range 633).all (fun i => Nat.beq (getSpec i).1 i) = true := by
  decide +kernel

private theorem map_filter_eq_filter_map {ns : List Nat}
    (hpid : ∀ i ∈ ns, (getSpec i).1 = i) :
    (ns.filter isActive584).map getSpec =
      (ns.map getSpec).filter (fun s => isActive584 s.1) := by
  induction ns with
  | nil => rfl
  | cons i rest ih =>
      have hi : (getSpec i).1 = i := hpid i List.mem_cons_self
      have hrest : ∀ j ∈ rest, (getSpec j).1 = j := fun j hj => hpid j (List.mem_cons_of_mem _ hj)
      simp only [List.filter_cons, List.map_cons, hi]
      cases isActive584 i <;> simp [ih hrest]

theorem allSpecs584_eq_filter :
    allSpecs584 = allSpecs633.filter (fun s => isActive584 s.1) := by
  unfold allSpecs584 activeIds584 allSpecs633
  exact map_filter_eq_filter_map (fun i hi =>
    Nat.eq_of_beq_eq_true (List.all_eq_true.mp getSpec_pid_eq i hi))

private def coveredIds584 : List Nat :=
  PureCerts586.shardIds586_00 ++
  PureCerts586.shardIds586_01 ++
  PureCerts586.shardIds586_02 ++
  PureCerts584.shardIds584_03 ++
  PureCerts586.shardIds586_04 ++
  PureCerts586.shardIds586_05 ++
  PureCerts586.shardIds586_06 ++
  PureCerts586.shardIds586_07 ++
  PureCerts586.shardIds586_08 ++
  PureCerts586.shardIds586_09 ++
  PureCerts586.shardIds586_10 ++
  PureCerts586.shardIds586_11 ++
  PureCerts586.shardIds586_12 ++
  PureCerts586.shardIds586_13 ++
  PureCerts586.shardIds586_14 ++
  PureCerts586.shardIds586_15 ++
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

private theorem coveredIds584_ok : checkIds coveredIds584 = true :=
  checkIds_append (checkIds_append (checkIds_append (checkIds_append (checkIds_append (checkIds_append (checkIds_append (checkIds_append (checkIds_append (checkIds_append (checkIds_append (checkIds_append (checkIds_append (checkIds_append (checkIds_append (checkIds_append (checkIds_append (checkIds_append (checkIds_append (checkIds_append (checkIds_append (checkIds_append (checkIds_append (checkIds_append (checkIds_append (checkIds_append (checkIds_append (checkIds_append (checkIds_append (checkIds_append (checkIds_append ((shard586_00_ok)) shard586_01_ok) shard586_02_ok) shard584_03_ok) shard586_04_ok) shard586_05_ok) shard586_06_ok) shard586_07_ok) shard586_08_ok) shard586_09_ok) shard586_10_ok) shard586_11_ok) shard586_12_ok) shard586_13_ok) shard586_14_ok) shard586_15_ok) shard586_16_ok) shard586_17_ok) shard586_18_ok) shard585_19_ok) shard586_20_ok) shard586_21_ok) shard586_22_ok) shard586_23_ok) shard586_24_ok) shard586_25_ok) shard586_26_ok) shard586_27_ok) shard586_28_ok) shard586_29_ok) shard586_30_ok) shard586_31_ok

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

private theorem all_active584_covered :
    activeIds584.all (fun i => hasNat i coveredIds584) = true := by
  decide +kernel

theorem checkSpec_getSpec_of_mem_activeIds584 {i : Nat} (hi : i ∈ activeIds584) :
    checkSpec (getSpec i) = true :=
  checkIds_mem coveredIds584_ok
    (mem_of_hasNat (List.all_eq_true.mp all_active584_covered i hi))

theorem allSpecs584_ok : ∀ s ∈ allSpecs584, checkSpec s = true := by
  intro s hs
  unfold allSpecs584 at hs
  rw [List.mem_map] at hs
  obtain ⟨i, hi, rfl⟩ := hs
  exact checkSpec_getSpec_of_mem_activeIds584 hi

end FastTangleCerts584
