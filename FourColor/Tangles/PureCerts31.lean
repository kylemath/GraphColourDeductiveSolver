import FastTangleData633

/-! # PureCerts31 (22 configs, RAM-isolated `SingleRuleK3.K3Prog` + Kempe) -/

namespace PureCerts633
open FastTangleData633

set_option maxRecDepth 2000000
set_option maxHeartbeats 0

def shardIds_31 : List Nat := [61, 64, 67, 69, 140] ++ [166] ++ [195] ++ [250] ++ [256] ++ [278] ++ [311] ++ [328, 331, 389] ++ [396] ++ [442] ++ [473] ++ [503] ++ [563] ++ [565] ++ [570, 599]

private theorem sub_31_0 : checkIds [61, 64, 67, 69, 140] = true := by decide +kernel
private theorem sub_31_1 : checkIds [166] = true := by decide +kernel
private theorem sub_31_2 : checkIds [195] = true := by decide +kernel
private theorem sub_31_3 : checkIds [250] = true := by decide +kernel
private theorem sub_31_4 : checkIds [256] = true := by decide +kernel
private theorem sub_31_5 : checkIds [278] = true := by decide +kernel
private theorem sub_31_6 : checkIds [311] = true := by decide +kernel
private theorem sub_31_7 : checkIds [328, 331, 389] = true := by decide +kernel
private theorem sub_31_8 : checkIds [396] = true := by decide +kernel
private theorem sub_31_9 : checkIds [442] = true := by decide +kernel
private theorem sub_31_10 : checkIds [473] = true := by decide +kernel
private theorem sub_31_11 : checkIds [503] = true := by decide +kernel
private theorem sub_31_12 : checkIds [563] = true := by decide +kernel
private theorem sub_31_13 : checkIds [565] = true := by decide +kernel
private theorem sub_31_14 : checkIds [570, 599] = true := by decide +kernel

theorem shard_31_ok : checkIds shardIds_31 = true :=
  checkIds_append (checkIds_append (checkIds_append (checkIds_append (checkIds_append (checkIds_append (checkIds_append (checkIds_append (checkIds_append (checkIds_append (checkIds_append (checkIds_append (checkIds_append (checkIds_append (sub_31_0) sub_31_1) sub_31_2) sub_31_3) sub_31_4) sub_31_5) sub_31_6) sub_31_7) sub_31_8) sub_31_9) sub_31_10) sub_31_11) sub_31_12) sub_31_13) sub_31_14

end PureCerts633
