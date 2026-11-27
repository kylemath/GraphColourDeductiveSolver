import FastTangleData633

/-! # PureCerts18 (21 configs, RAM-isolated `SingleRuleK3.K3Prog` + Kempe) -/

namespace PureCerts633
open FastTangleData633

set_option maxRecDepth 2000000
set_option maxHeartbeats 0

def shardIds_18 : List Nat := [1, 36, 48, 98] ++ [102] ++ [121, 173] ++ [182] ++ [208] ++ [230] ++ [298] ++ [354, 364] ++ [372] ++ [420] ++ [457] ++ [488] ++ [525] ++ [542] ++ [573] ++ [608]

private theorem sub_18_0 : checkIds [1, 36, 48, 98] = true := by decide +kernel
private theorem sub_18_1 : checkIds [102] = true := by decide +kernel
private theorem sub_18_2 : checkIds [121, 173] = true := by decide +kernel
private theorem sub_18_3 : checkIds [182] = true := by decide +kernel
private theorem sub_18_4 : checkIds [208] = true := by decide +kernel
private theorem sub_18_5 : checkIds [230] = true := by decide +kernel
private theorem sub_18_6 : checkIds [298] = true := by decide +kernel
private theorem sub_18_7 : checkIds [354, 364] = true := by decide +kernel
private theorem sub_18_8 : checkIds [372] = true := by decide +kernel
private theorem sub_18_9 : checkIds [420] = true := by decide +kernel
private theorem sub_18_10 : checkIds [457] = true := by decide +kernel
private theorem sub_18_11 : checkIds [488] = true := by decide +kernel
private theorem sub_18_12 : checkIds [525] = true := by decide +kernel
private theorem sub_18_13 : checkIds [542] = true := by decide +kernel
private theorem sub_18_14 : checkIds [573] = true := by decide +kernel
private theorem sub_18_15 : checkIds [608] = true := by decide +kernel

theorem shard_18_ok : checkIds shardIds_18 = true :=
  checkIds_append (checkIds_append (checkIds_append (checkIds_append (checkIds_append (checkIds_append (checkIds_append (checkIds_append (checkIds_append (checkIds_append (checkIds_append (checkIds_append (checkIds_append (checkIds_append (checkIds_append (sub_18_0) sub_18_1) sub_18_2) sub_18_3) sub_18_4) sub_18_5) sub_18_6) sub_18_7) sub_18_8) sub_18_9) sub_18_10) sub_18_11) sub_18_12) sub_18_13) sub_18_14) sub_18_15

end PureCerts633
