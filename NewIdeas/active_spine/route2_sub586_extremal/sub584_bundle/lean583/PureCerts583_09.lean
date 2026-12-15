import FastTangleData633

/-! # PureCerts583_09 (`cid = 167` removed, RAM-isolated `SingleRuleK3.K3Prog` + Kempe) -/

namespace PureCerts583
open FastTangleData633

set_option maxRecDepth 2000000
set_option maxHeartbeats 0

def shardIds583_09 : List Nat := [17] ++ [22] ++ [25, 27, 81, 84, 150] ++ [196] ++ [221] ++ [267] ++ [289] ++ [321] ++ [335, 353, 411] ++ [445] ++ [490] ++ [511] ++ [518] ++ [594]

private theorem sub583_09_0 : checkIds [17] = true := by decide +kernel
private theorem sub583_09_1 : checkIds [22] = true := by decide +kernel
private theorem sub583_09_2 : checkIds [25, 27, 81, 84, 150] = true := by decide +kernel
private theorem sub583_09_3 : checkIds [196] = true := by decide +kernel
private theorem sub583_09_4 : checkIds [221] = true := by decide +kernel
private theorem sub583_09_5 : checkIds [267] = true := by decide +kernel
private theorem sub583_09_6 : checkIds [289] = true := by decide +kernel
private theorem sub583_09_7 : checkIds [321] = true := by decide +kernel
private theorem sub583_09_8 : checkIds [335, 353, 411] = true := by decide +kernel
private theorem sub583_09_9 : checkIds [445] = true := by decide +kernel
private theorem sub583_09_10 : checkIds [490] = true := by decide +kernel
private theorem sub583_09_11 : checkIds [511] = true := by decide +kernel
private theorem sub583_09_12 : checkIds [518] = true := by decide +kernel
private theorem sub583_09_13 : checkIds [594] = true := by decide +kernel

theorem shard583_09_ok : checkIds shardIds583_09 = true :=
  checkIds_append (checkIds_append (checkIds_append (checkIds_append (checkIds_append (checkIds_append (checkIds_append (checkIds_append (checkIds_append (checkIds_append (checkIds_append (checkIds_append (checkIds_append (sub583_09_0) sub583_09_1) sub583_09_2) sub583_09_3) sub583_09_4) sub583_09_5) sub583_09_6) sub583_09_7) sub583_09_8) sub583_09_9) sub583_09_10) sub583_09_11) sub583_09_12) sub583_09_13

end PureCerts583
