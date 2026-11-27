import FastTangleData633

/-! # PureCerts30 (22 configs, RAM-isolated `SingleRuleK3.K3Prog` + Kempe) -/

namespace PureCerts633
open FastTangleData633

set_option maxRecDepth 2000000
set_option maxHeartbeats 0

def shardIds_30 : List Nat := [21, 60, 63, 66, 139] ++ [165] ++ [194] ++ [249] ++ [255] ++ [277] ++ [310] ++ [327, 330, 388] ++ [395] ++ [441] ++ [472] ++ [502] ++ [562] ++ [564] ++ [569, 598]

private theorem sub_30_0 : checkIds [21, 60, 63, 66, 139] = true := by decide +kernel
private theorem sub_30_1 : checkIds [165] = true := by decide +kernel
private theorem sub_30_2 : checkIds [194] = true := by decide +kernel
private theorem sub_30_3 : checkIds [249] = true := by decide +kernel
private theorem sub_30_4 : checkIds [255] = true := by decide +kernel
private theorem sub_30_5 : checkIds [277] = true := by decide +kernel
private theorem sub_30_6 : checkIds [310] = true := by decide +kernel
private theorem sub_30_7 : checkIds [327, 330, 388] = true := by decide +kernel
private theorem sub_30_8 : checkIds [395] = true := by decide +kernel
private theorem sub_30_9 : checkIds [441] = true := by decide +kernel
private theorem sub_30_10 : checkIds [472] = true := by decide +kernel
private theorem sub_30_11 : checkIds [502] = true := by decide +kernel
private theorem sub_30_12 : checkIds [562] = true := by decide +kernel
private theorem sub_30_13 : checkIds [564] = true := by decide +kernel
private theorem sub_30_14 : checkIds [569, 598] = true := by decide +kernel

theorem shard_30_ok : checkIds shardIds_30 = true :=
  checkIds_append (checkIds_append (checkIds_append (checkIds_append (checkIds_append (checkIds_append (checkIds_append (checkIds_append (checkIds_append (checkIds_append (checkIds_append (checkIds_append (checkIds_append (checkIds_append (sub_30_0) sub_30_1) sub_30_2) sub_30_3) sub_30_4) sub_30_5) sub_30_6) sub_30_7) sub_30_8) sub_30_9) sub_30_10) sub_30_11) sub_30_12) sub_30_13) sub_30_14

end PureCerts633
