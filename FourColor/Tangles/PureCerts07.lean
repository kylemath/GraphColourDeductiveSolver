import FastTangleData633

/-! # PureCerts07 (19 configs, RAM-isolated `SingleRuleK3.K3Prog` + Kempe) -/

namespace PureCerts633
open FastTangleData633

set_option maxRecDepth 2000000
set_option maxHeartbeats 0

def shardIds_07 : List Nat := [11, 13, 15, 71, 80, 148] ++ [218] ++ [265] ++ [287] ++ [319] ++ [333, 351, 409] ++ [443] ++ [482] ++ [483] ++ [515] ++ [592] ++ [620]

private theorem sub_07_0 : checkIds [11, 13, 15, 71, 80, 148] = true := by decide +kernel
private theorem sub_07_1 : checkIds [218] = true := by decide +kernel
private theorem sub_07_2 : checkIds [265] = true := by decide +kernel
private theorem sub_07_3 : checkIds [287] = true := by decide +kernel
private theorem sub_07_4 : checkIds [319] = true := by decide +kernel
private theorem sub_07_5 : checkIds [333, 351, 409] = true := by decide +kernel
private theorem sub_07_6 : checkIds [443] = true := by decide +kernel
private theorem sub_07_7 : checkIds [482] = true := by decide +kernel
private theorem sub_07_8 : checkIds [483] = true := by decide +kernel
private theorem sub_07_9 : checkIds [515] = true := by decide +kernel
private theorem sub_07_10 : checkIds [592] = true := by decide +kernel
private theorem sub_07_11 : checkIds [620] = true := by decide +kernel

theorem shard_07_ok : checkIds shardIds_07 = true :=
  checkIds_append (checkIds_append (checkIds_append (checkIds_append (checkIds_append (checkIds_append (checkIds_append (checkIds_append (checkIds_append (checkIds_append (checkIds_append (sub_07_0) sub_07_1) sub_07_2) sub_07_3) sub_07_4) sub_07_5) sub_07_6) sub_07_7) sub_07_8) sub_07_9) sub_07_10) sub_07_11

end PureCerts633
