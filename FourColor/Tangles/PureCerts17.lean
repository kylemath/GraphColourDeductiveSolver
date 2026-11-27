import FastTangleData633

/-! # PureCerts17 (21 configs, RAM-isolated `SingleRuleK3.K3Prog` + Kempe) -/

namespace PureCerts633
open FastTangleData633

set_option maxRecDepth 2000000
set_option maxHeartbeats 0

def shardIds_17 : List Nat := [23, 35, 46, 97] ++ [101] ++ [120, 172] ++ [181] ++ [207] ++ [229] ++ [284] ++ [297] ++ [349, 363, 419] ++ [456] ++ [487] ++ [524] ++ [541] ++ [572] ++ [607]

private theorem sub_17_0 : checkIds [23, 35, 46, 97] = true := by decide +kernel
private theorem sub_17_1 : checkIds [101] = true := by decide +kernel
private theorem sub_17_2 : checkIds [120, 172] = true := by decide +kernel
private theorem sub_17_3 : checkIds [181] = true := by decide +kernel
private theorem sub_17_4 : checkIds [207] = true := by decide +kernel
private theorem sub_17_5 : checkIds [229] = true := by decide +kernel
private theorem sub_17_6 : checkIds [284] = true := by decide +kernel
private theorem sub_17_7 : checkIds [297] = true := by decide +kernel
private theorem sub_17_8 : checkIds [349, 363, 419] = true := by decide +kernel
private theorem sub_17_9 : checkIds [456] = true := by decide +kernel
private theorem sub_17_10 : checkIds [487] = true := by decide +kernel
private theorem sub_17_11 : checkIds [524] = true := by decide +kernel
private theorem sub_17_12 : checkIds [541] = true := by decide +kernel
private theorem sub_17_13 : checkIds [572] = true := by decide +kernel
private theorem sub_17_14 : checkIds [607] = true := by decide +kernel

theorem shard_17_ok : checkIds shardIds_17 = true :=
  checkIds_append (checkIds_append (checkIds_append (checkIds_append (checkIds_append (checkIds_append (checkIds_append (checkIds_append (checkIds_append (checkIds_append (checkIds_append (checkIds_append (checkIds_append (checkIds_append (sub_17_0) sub_17_1) sub_17_2) sub_17_3) sub_17_4) sub_17_5) sub_17_6) sub_17_7) sub_17_8) sub_17_9) sub_17_10) sub_17_11) sub_17_12) sub_17_13) sub_17_14

end PureCerts633
