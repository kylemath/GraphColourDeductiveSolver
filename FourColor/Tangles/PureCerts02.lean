import FastTangleData633

/-! # PureCerts02 (16 configs, RAM-isolated `SingleRuleK3.K3Prog` + Kempe) -/

namespace PureCerts633
open FastTangleData633

set_option maxRecDepth 2000000
set_option maxHeartbeats 0

def shardIds_02 : List Nat := [73, 143] ++ [206] ++ [260] ++ [281] ++ [314] ++ [344, 392] ++ [436] ++ [452] ++ [476] ++ [506] ++ [585] ++ [610] ++ [613] ++ [621]

private theorem sub_02_0 : checkIds [73, 143] = true := by decide +kernel
private theorem sub_02_1 : checkIds [206] = true := by decide +kernel
private theorem sub_02_2 : checkIds [260] = true := by decide +kernel
private theorem sub_02_3 : checkIds [281] = true := by decide +kernel
private theorem sub_02_4 : checkIds [314] = true := by decide +kernel
private theorem sub_02_5 : checkIds [344, 392] = true := by decide +kernel
private theorem sub_02_6 : checkIds [436] = true := by decide +kernel
private theorem sub_02_7 : checkIds [452] = true := by decide +kernel
private theorem sub_02_8 : checkIds [476] = true := by decide +kernel
private theorem sub_02_9 : checkIds [506] = true := by decide +kernel
private theorem sub_02_10 : checkIds [585] = true := by decide +kernel
private theorem sub_02_11 : checkIds [610] = true := by decide +kernel
private theorem sub_02_12 : checkIds [613] = true := by decide +kernel
private theorem sub_02_13 : checkIds [621] = true := by decide +kernel

theorem shard_02_ok : checkIds shardIds_02 = true :=
  checkIds_append (checkIds_append (checkIds_append (checkIds_append (checkIds_append (checkIds_append (checkIds_append (checkIds_append (checkIds_append (checkIds_append (checkIds_append (checkIds_append (checkIds_append (sub_02_0) sub_02_1) sub_02_2) sub_02_3) sub_02_4) sub_02_5) sub_02_6) sub_02_7) sub_02_8) sub_02_9) sub_02_10) sub_02_11) sub_02_12) sub_02_13

end PureCerts633
