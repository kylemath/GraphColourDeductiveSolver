import FastTangleData633

/-! # PureCerts13 (21 configs, RAM-isolated `SingleRuleK3.K3Prog` + Kempe) -/

namespace PureCerts633
open FastTangleData633

set_option maxRecDepth 2000000
set_option maxHeartbeats 0

def shardIds_13 : List Nat := [2, 31, 40] ++ [90] ++ [91, 115, 155] ++ [171] ++ [200] ++ [225] ++ [272] ++ [293] ++ [339, 358] ++ [398] ++ [415] ++ [449] ++ [519] ++ [533] ++ [555] ++ [602]

private theorem sub_13_0 : checkIds [2, 31, 40] = true := by decide +kernel
private theorem sub_13_1 : checkIds [90] = true := by decide +kernel
private theorem sub_13_2 : checkIds [91, 115, 155] = true := by decide +kernel
private theorem sub_13_3 : checkIds [171] = true := by decide +kernel
private theorem sub_13_4 : checkIds [200] = true := by decide +kernel
private theorem sub_13_5 : checkIds [225] = true := by decide +kernel
private theorem sub_13_6 : checkIds [272] = true := by decide +kernel
private theorem sub_13_7 : checkIds [293] = true := by decide +kernel
private theorem sub_13_8 : checkIds [339, 358] = true := by decide +kernel
private theorem sub_13_9 : checkIds [398] = true := by decide +kernel
private theorem sub_13_10 : checkIds [415] = true := by decide +kernel
private theorem sub_13_11 : checkIds [449] = true := by decide +kernel
private theorem sub_13_12 : checkIds [519] = true := by decide +kernel
private theorem sub_13_13 : checkIds [533] = true := by decide +kernel
private theorem sub_13_14 : checkIds [555] = true := by decide +kernel
private theorem sub_13_15 : checkIds [602] = true := by decide +kernel

theorem shard_13_ok : checkIds shardIds_13 = true :=
  checkIds_append (checkIds_append (checkIds_append (checkIds_append (checkIds_append (checkIds_append (checkIds_append (checkIds_append (checkIds_append (checkIds_append (checkIds_append (checkIds_append (checkIds_append (checkIds_append (checkIds_append (sub_13_0) sub_13_1) sub_13_2) sub_13_3) sub_13_4) sub_13_5) sub_13_6) sub_13_7) sub_13_8) sub_13_9) sub_13_10) sub_13_11) sub_13_12) sub_13_13) sub_13_14) sub_13_15

end PureCerts633
