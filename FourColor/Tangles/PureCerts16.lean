import FastTangleData633

/-! # PureCerts16 (21 configs, RAM-isolated `SingleRuleK3.K3Prog` + Kempe) -/

namespace PureCerts633
open FastTangleData633

set_option maxRecDepth 2000000
set_option maxHeartbeats 0

def shardIds_16 : List Nat := [7, 34, 43, 96] ++ [100] ++ [119, 158] ++ [180] ++ [205] ++ [228] ++ [275] ++ [296] ++ [348, 361, 418] ++ [455] ++ [486] ++ [523] ++ [540] ++ [560] ++ [606]

private theorem sub_16_0 : checkIds [7, 34, 43, 96] = true := by decide +kernel
private theorem sub_16_1 : checkIds [100] = true := by decide +kernel
private theorem sub_16_2 : checkIds [119, 158] = true := by decide +kernel
private theorem sub_16_3 : checkIds [180] = true := by decide +kernel
private theorem sub_16_4 : checkIds [205] = true := by decide +kernel
private theorem sub_16_5 : checkIds [228] = true := by decide +kernel
private theorem sub_16_6 : checkIds [275] = true := by decide +kernel
private theorem sub_16_7 : checkIds [296] = true := by decide +kernel
private theorem sub_16_8 : checkIds [348, 361, 418] = true := by decide +kernel
private theorem sub_16_9 : checkIds [455] = true := by decide +kernel
private theorem sub_16_10 : checkIds [486] = true := by decide +kernel
private theorem sub_16_11 : checkIds [523] = true := by decide +kernel
private theorem sub_16_12 : checkIds [540] = true := by decide +kernel
private theorem sub_16_13 : checkIds [560] = true := by decide +kernel
private theorem sub_16_14 : checkIds [606] = true := by decide +kernel

theorem shard_16_ok : checkIds shardIds_16 = true :=
  checkIds_append (checkIds_append (checkIds_append (checkIds_append (checkIds_append (checkIds_append (checkIds_append (checkIds_append (checkIds_append (checkIds_append (checkIds_append (checkIds_append (checkIds_append (checkIds_append (sub_16_0) sub_16_1) sub_16_2) sub_16_3) sub_16_4) sub_16_5) sub_16_6) sub_16_7) sub_16_8) sub_16_9) sub_16_10) sub_16_11) sub_16_12) sub_16_13) sub_16_14

end PureCerts633
