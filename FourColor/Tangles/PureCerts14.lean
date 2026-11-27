import FastTangleData633

/-! # PureCerts14 (21 configs, RAM-isolated `SingleRuleK3.K3Prog` + Kempe) -/

namespace PureCerts633
open FastTangleData633

set_option maxRecDepth 2000000
set_option maxHeartbeats 0

def shardIds_14 : List Nat := [3, 32, 41, 92] ++ [94] ++ [117, 156] ++ [177] ++ [203] ++ [226] ++ [273] ++ [294] ++ [340, 359] ++ [400] ++ [416] ++ [453] ++ [520] ++ [534] ++ [556] ++ [603]

private theorem sub_14_0 : checkIds [3, 32, 41, 92] = true := by decide +kernel
private theorem sub_14_1 : checkIds [94] = true := by decide +kernel
private theorem sub_14_2 : checkIds [117, 156] = true := by decide +kernel
private theorem sub_14_3 : checkIds [177] = true := by decide +kernel
private theorem sub_14_4 : checkIds [203] = true := by decide +kernel
private theorem sub_14_5 : checkIds [226] = true := by decide +kernel
private theorem sub_14_6 : checkIds [273] = true := by decide +kernel
private theorem sub_14_7 : checkIds [294] = true := by decide +kernel
private theorem sub_14_8 : checkIds [340, 359] = true := by decide +kernel
private theorem sub_14_9 : checkIds [400] = true := by decide +kernel
private theorem sub_14_10 : checkIds [416] = true := by decide +kernel
private theorem sub_14_11 : checkIds [453] = true := by decide +kernel
private theorem sub_14_12 : checkIds [520] = true := by decide +kernel
private theorem sub_14_13 : checkIds [534] = true := by decide +kernel
private theorem sub_14_14 : checkIds [556] = true := by decide +kernel
private theorem sub_14_15 : checkIds [603] = true := by decide +kernel

theorem shard_14_ok : checkIds shardIds_14 = true :=
  checkIds_append (checkIds_append (checkIds_append (checkIds_append (checkIds_append (checkIds_append (checkIds_append (checkIds_append (checkIds_append (checkIds_append (checkIds_append (checkIds_append (checkIds_append (checkIds_append (checkIds_append (sub_14_0) sub_14_1) sub_14_2) sub_14_3) sub_14_4) sub_14_5) sub_14_6) sub_14_7) sub_14_8) sub_14_9) sub_14_10) sub_14_11) sub_14_12) sub_14_13) sub_14_14) sub_14_15

end PureCerts633
