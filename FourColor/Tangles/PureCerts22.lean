import FastTangleData633

/-! # PureCerts22 (20 configs, RAM-isolated `SingleRuleK3.K3Prog` + Kempe) -/

namespace PureCerts633
open FastTangleData633

set_option maxRecDepth 2000000
set_option maxHeartbeats 0

def shardIds_22 : List Nat := [52, 76] ++ [107] ++ [125, 127, 178] ++ [186] ++ [213] ++ [234] ++ [302] ++ [369] ++ [378] ++ [402, 427] ++ [463] ++ [494] ++ [536] ++ [547] ++ [577] ++ [624]

private theorem sub_22_0 : checkIds [52, 76] = true := by decide +kernel
private theorem sub_22_1 : checkIds [107] = true := by decide +kernel
private theorem sub_22_2 : checkIds [125, 127, 178] = true := by decide +kernel
private theorem sub_22_3 : checkIds [186] = true := by decide +kernel
private theorem sub_22_4 : checkIds [213] = true := by decide +kernel
private theorem sub_22_5 : checkIds [234] = true := by decide +kernel
private theorem sub_22_6 : checkIds [302] = true := by decide +kernel
private theorem sub_22_7 : checkIds [369] = true := by decide +kernel
private theorem sub_22_8 : checkIds [378] = true := by decide +kernel
private theorem sub_22_9 : checkIds [402, 427] = true := by decide +kernel
private theorem sub_22_10 : checkIds [463] = true := by decide +kernel
private theorem sub_22_11 : checkIds [494] = true := by decide +kernel
private theorem sub_22_12 : checkIds [536] = true := by decide +kernel
private theorem sub_22_13 : checkIds [547] = true := by decide +kernel
private theorem sub_22_14 : checkIds [577] = true := by decide +kernel
private theorem sub_22_15 : checkIds [624] = true := by decide +kernel

theorem shard_22_ok : checkIds shardIds_22 = true :=
  checkIds_append (checkIds_append (checkIds_append (checkIds_append (checkIds_append (checkIds_append (checkIds_append (checkIds_append (checkIds_append (checkIds_append (checkIds_append (checkIds_append (checkIds_append (checkIds_append (checkIds_append (sub_22_0) sub_22_1) sub_22_2) sub_22_3) sub_22_4) sub_22_5) sub_22_6) sub_22_7) sub_22_8) sub_22_9) sub_22_10) sub_22_11) sub_22_12) sub_22_13) sub_22_14) sub_22_15

end PureCerts633
