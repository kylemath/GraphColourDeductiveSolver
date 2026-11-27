import FastTangleData633

/-! # PureCerts05 (17 configs, RAM-isolated `SingleRuleK3.K3Prog` + Kempe) -/

namespace PureCerts633
open FastTangleData633

set_option maxRecDepth 2000000
set_option maxHeartbeats 0

def shardIds_05 : List Nat := [5, 10, 78, 146] ++ [215] ++ [263] ++ [285] ++ [317] ++ [347, 407] ++ [439] ++ [464] ++ [479] ++ [510] ++ [588] ++ [618] ++ [632]

private theorem sub_05_0 : checkIds [5, 10, 78, 146] = true := by decide +kernel
private theorem sub_05_1 : checkIds [215] = true := by decide +kernel
private theorem sub_05_2 : checkIds [263] = true := by decide +kernel
private theorem sub_05_3 : checkIds [285] = true := by decide +kernel
private theorem sub_05_4 : checkIds [317] = true := by decide +kernel
private theorem sub_05_5 : checkIds [347, 407] = true := by decide +kernel
private theorem sub_05_6 : checkIds [439] = true := by decide +kernel
private theorem sub_05_7 : checkIds [464] = true := by decide +kernel
private theorem sub_05_8 : checkIds [479] = true := by decide +kernel
private theorem sub_05_9 : checkIds [510] = true := by decide +kernel
private theorem sub_05_10 : checkIds [588] = true := by decide +kernel
private theorem sub_05_11 : checkIds [618] = true := by decide +kernel
private theorem sub_05_12 : checkIds [632] = true := by decide +kernel

theorem shard_05_ok : checkIds shardIds_05 = true :=
  checkIds_append (checkIds_append (checkIds_append (checkIds_append (checkIds_append (checkIds_append (checkIds_append (checkIds_append (checkIds_append (checkIds_append (checkIds_append (checkIds_append (sub_05_0) sub_05_1) sub_05_2) sub_05_3) sub_05_4) sub_05_5) sub_05_6) sub_05_7) sub_05_8) sub_05_9) sub_05_10) sub_05_11) sub_05_12

end PureCerts633
