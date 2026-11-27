import FastTangleData633

/-! # PureCerts10 (21 configs, RAM-isolated `SingleRuleK3.K3Prog` + Kempe) -/

namespace PureCerts633
open FastTangleData633

set_option maxRecDepth 2000000
set_option maxHeartbeats 0

def shardIds_10 : List Nat := [20, 26, 28] ++ [82] ++ [85, 104, 152] ++ [168] ++ [197] ++ [222] ++ [268] ++ [290] ++ [322] ++ [336, 355, 412] ++ [446] ++ [507] ++ [513] ++ [530] ++ [595]

private theorem sub_10_0 : checkIds [20, 26, 28] = true := by decide +kernel
private theorem sub_10_1 : checkIds [82] = true := by decide +kernel
private theorem sub_10_2 : checkIds [85, 104, 152] = true := by decide +kernel
private theorem sub_10_3 : checkIds [168] = true := by decide +kernel
private theorem sub_10_4 : checkIds [197] = true := by decide +kernel
private theorem sub_10_5 : checkIds [222] = true := by decide +kernel
private theorem sub_10_6 : checkIds [268] = true := by decide +kernel
private theorem sub_10_7 : checkIds [290] = true := by decide +kernel
private theorem sub_10_8 : checkIds [322] = true := by decide +kernel
private theorem sub_10_9 : checkIds [336, 355, 412] = true := by decide +kernel
private theorem sub_10_10 : checkIds [446] = true := by decide +kernel
private theorem sub_10_11 : checkIds [507] = true := by decide +kernel
private theorem sub_10_12 : checkIds [513] = true := by decide +kernel
private theorem sub_10_13 : checkIds [530] = true := by decide +kernel
private theorem sub_10_14 : checkIds [595] = true := by decide +kernel

theorem shard_10_ok : checkIds shardIds_10 = true :=
  checkIds_append (checkIds_append (checkIds_append (checkIds_append (checkIds_append (checkIds_append (checkIds_append (checkIds_append (checkIds_append (checkIds_append (checkIds_append (checkIds_append (checkIds_append (checkIds_append (sub_10_0) sub_10_1) sub_10_2) sub_10_3) sub_10_4) sub_10_5) sub_10_6) sub_10_7) sub_10_8) sub_10_9) sub_10_10) sub_10_11) sub_10_12) sub_10_13) sub_10_14

end PureCerts633
