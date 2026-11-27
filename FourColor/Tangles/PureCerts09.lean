import FastTangleData633

/-! # PureCerts09 (21 configs, RAM-isolated `SingleRuleK3.K3Prog` + Kempe) -/

namespace PureCerts633
open FastTangleData633

set_option maxRecDepth 2000000
set_option maxHeartbeats 0

def shardIds_09 : List Nat := [17] ++ [22] ++ [25, 27, 81, 84, 150] ++ [167] ++ [196] ++ [221] ++ [267] ++ [289] ++ [321] ++ [335, 353, 411] ++ [445] ++ [490] ++ [511] ++ [518] ++ [594]

private theorem sub_09_0 : checkIds [17] = true := by decide +kernel
private theorem sub_09_1 : checkIds [22] = true := by decide +kernel
private theorem sub_09_2 : checkIds [25, 27, 81, 84, 150] = true := by decide +kernel
private theorem sub_09_3 : checkIds [167] = true := by decide +kernel
private theorem sub_09_4 : checkIds [196] = true := by decide +kernel
private theorem sub_09_5 : checkIds [221] = true := by decide +kernel
private theorem sub_09_6 : checkIds [267] = true := by decide +kernel
private theorem sub_09_7 : checkIds [289] = true := by decide +kernel
private theorem sub_09_8 : checkIds [321] = true := by decide +kernel
private theorem sub_09_9 : checkIds [335, 353, 411] = true := by decide +kernel
private theorem sub_09_10 : checkIds [445] = true := by decide +kernel
private theorem sub_09_11 : checkIds [490] = true := by decide +kernel
private theorem sub_09_12 : checkIds [511] = true := by decide +kernel
private theorem sub_09_13 : checkIds [518] = true := by decide +kernel
private theorem sub_09_14 : checkIds [594] = true := by decide +kernel

theorem shard_09_ok : checkIds shardIds_09 = true :=
  checkIds_append (checkIds_append (checkIds_append (checkIds_append (checkIds_append (checkIds_append (checkIds_append (checkIds_append (checkIds_append (checkIds_append (checkIds_append (checkIds_append (checkIds_append (checkIds_append (sub_09_0) sub_09_1) sub_09_2) sub_09_3) sub_09_4) sub_09_5) sub_09_6) sub_09_7) sub_09_8) sub_09_9) sub_09_10) sub_09_11) sub_09_12) sub_09_13) sub_09_14

end PureCerts633
