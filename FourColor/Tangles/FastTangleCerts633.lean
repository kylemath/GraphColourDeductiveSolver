import PureCerts00
import PureCerts01
import PureCerts02
import PureCerts03
import PureCerts04
import PureCerts05
import PureCerts06
import PureCerts07
import PureCerts08
import PureCerts09
import PureCerts10
import PureCerts11
import PureCerts12
import PureCerts13
import PureCerts14
import PureCerts15
import PureCerts16
import PureCerts17
import PureCerts18
import PureCerts19
import PureCerts20
import PureCerts21
import PureCerts22
import PureCerts23
import PureCerts24
import PureCerts25
import PureCerts26
import PureCerts27
import PureCerts28
import PureCerts29
import PureCerts30
import PureCerts31

/-!
# FastTangleCerts633: Aggregated Pure-Kernel 633-Configuration Certificate Theorem

Combines all `32` balanced pure-kernel certificate shards into a single universal theorem
`allSpecs633_ok : ∀ s ∈ allSpecs633, checkSpec s = true` with zero `native_decide` and zero `sorry`.
-/

namespace FastTangleCerts633
open FastTangleData633 PureCerts633

private def coveredIds : List Nat :=
  PureCerts633.shardIds_00 ++
  PureCerts633.shardIds_01 ++
  PureCerts633.shardIds_02 ++
  PureCerts633.shardIds_03 ++
  PureCerts633.shardIds_04 ++
  PureCerts633.shardIds_05 ++
  PureCerts633.shardIds_06 ++
  PureCerts633.shardIds_07 ++
  PureCerts633.shardIds_08 ++
  PureCerts633.shardIds_09 ++
  PureCerts633.shardIds_10 ++
  PureCerts633.shardIds_11 ++
  PureCerts633.shardIds_12 ++
  PureCerts633.shardIds_13 ++
  PureCerts633.shardIds_14 ++
  PureCerts633.shardIds_15 ++
  PureCerts633.shardIds_16 ++
  PureCerts633.shardIds_17 ++
  PureCerts633.shardIds_18 ++
  PureCerts633.shardIds_19 ++
  PureCerts633.shardIds_20 ++
  PureCerts633.shardIds_21 ++
  PureCerts633.shardIds_22 ++
  PureCerts633.shardIds_23 ++
  PureCerts633.shardIds_24 ++
  PureCerts633.shardIds_25 ++
  PureCerts633.shardIds_26 ++
  PureCerts633.shardIds_27 ++
  PureCerts633.shardIds_28 ++
  PureCerts633.shardIds_29 ++
  PureCerts633.shardIds_30 ++
  PureCerts633.shardIds_31

private theorem checkIds_mem {ids : List Nat} (h : checkIds ids = true) {cid : Nat}
    (hm : cid ∈ ids) : checkSpec (getSpec cid) = true := by
  unfold checkIds at h
  exact List.all_eq_true.mp h cid hm

private theorem coveredIds_ok : checkIds coveredIds = true :=
  checkIds_append (checkIds_append (checkIds_append (checkIds_append (checkIds_append (checkIds_append (checkIds_append (checkIds_append (checkIds_append (checkIds_append (checkIds_append (checkIds_append (checkIds_append (checkIds_append (checkIds_append (checkIds_append (checkIds_append (checkIds_append (checkIds_append (checkIds_append (checkIds_append (checkIds_append (checkIds_append (checkIds_append (checkIds_append (checkIds_append (checkIds_append (checkIds_append (checkIds_append (checkIds_append (checkIds_append (shard_00_ok) shard_01_ok) shard_02_ok) shard_03_ok) shard_04_ok) shard_05_ok) shard_06_ok) shard_07_ok) shard_08_ok) shard_09_ok) shard_10_ok) shard_11_ok) shard_12_ok) shard_13_ok) shard_14_ok) shard_15_ok) shard_16_ok) shard_17_ok) shard_18_ok) shard_19_ok) shard_20_ok) shard_21_ok) shard_22_ok) shard_23_ok) shard_24_ok) shard_25_ok) shard_26_ok) shard_27_ok) shard_28_ok) shard_29_ok) shard_30_ok) shard_31_ok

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

private theorem all_lt633_covered :
    (List.range 633).all (fun i => hasNat i coveredIds) = true := by
  decide +kernel

private theorem checkSpec_getSpec_of_lt {i : Nat} (hi : i < 633) :
    checkSpec (getSpec i) = true :=
  checkIds_mem coveredIds_ok
    (mem_of_hasNat (List.all_eq_true.mp all_lt633_covered i (List.mem_range.mpr hi)))

theorem allSpecs633_ok : ∀ s ∈ allSpecs633, checkSpec s = true := by
  intro s hs
  unfold allSpecs633 at hs
  rw [List.mem_map] at hs
  obtain ⟨i, hi, rfl⟩ := hs
  exact checkSpec_getSpec_of_lt (List.mem_range.mp hi)

end FastTangleCerts633
