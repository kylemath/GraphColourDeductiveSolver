import FastTangleData633

/-! # PureCerts03 (17 configs, RAM-isolated `SingleRuleK3.K3Prog` + Kempe) -/

namespace PureCerts633
open FastTangleData633

set_option maxRecDepth 2000000
set_option maxHeartbeats 0

def shardIds_03 : List Nat := [8, 74, 144] ++ [212] ++ [261] ++ [282] ++ [315] ++ [343, 345, 405] ++ [437] ++ [461] ++ [477] ++ [508] ++ [586] ++ [614] ++ [622]

private theorem sub_03_0 : checkIds [8, 74, 144] = true := by decide +kernel
private theorem sub_03_1 : checkIds [212] = true := by decide +kernel
private theorem sub_03_2 : checkIds [261] = true := by decide +kernel
private theorem sub_03_3 : checkIds [282] = true := by decide +kernel
private theorem sub_03_4 : checkIds [315] = true := by decide +kernel
private theorem sub_03_5 : checkIds [343, 345, 405] = true := by decide +kernel
private theorem sub_03_6 : checkIds [437] = true := by decide +kernel
private theorem sub_03_7 : checkIds [461] = true := by decide +kernel
private theorem sub_03_8 : checkIds [477] = true := by decide +kernel
private theorem sub_03_9 : checkIds [508] = true := by decide +kernel
private theorem sub_03_10 : checkIds [586] = true := by decide +kernel
private theorem sub_03_11 : checkIds [614] = true := by decide +kernel
private theorem sub_03_12 : checkIds [622] = true := by decide +kernel

theorem shard_03_ok : checkIds shardIds_03 = true :=
  checkIds_append (checkIds_append (checkIds_append (checkIds_append (checkIds_append (checkIds_append (checkIds_append (checkIds_append (checkIds_append (checkIds_append (checkIds_append (checkIds_append (sub_03_0) sub_03_1) sub_03_2) sub_03_3) sub_03_4) sub_03_5) sub_03_6) sub_03_7) sub_03_8) sub_03_9) sub_03_10) sub_03_11) sub_03_12

end PureCerts633
