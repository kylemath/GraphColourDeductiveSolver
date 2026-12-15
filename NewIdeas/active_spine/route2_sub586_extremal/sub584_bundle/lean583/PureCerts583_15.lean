import FastTangleData633

/-! # PureCerts583_15 (`cid = 295` removed, RAM-isolated `SingleRuleK3.K3Prog` + Kempe) -/

namespace PureCerts583
open FastTangleData633

set_option maxRecDepth 2000000
set_option maxHeartbeats 0

def shardIds583_15 : List Nat := [4, 33, 42] ++ [95] ++ [118, 157] ++ [179] ++ [204] ++ [227] ++ [274] ++ [341, 360, 417] ++ [454] ++ [521] ++ [535] ++ [559] ++ [604]

private theorem sub583_15_0 : checkIds [4, 33, 42] = true := by decide +kernel
private theorem sub583_15_1 : checkIds [95] = true := by decide +kernel
private theorem sub583_15_2 : checkIds [118, 157] = true := by decide +kernel
private theorem sub583_15_3 : checkIds [179] = true := by decide +kernel
private theorem sub583_15_4 : checkIds [204] = true := by decide +kernel
private theorem sub583_15_5 : checkIds [227] = true := by decide +kernel
private theorem sub583_15_6 : checkIds [274] = true := by decide +kernel
private theorem sub583_15_7 : checkIds [341, 360, 417] = true := by decide +kernel
private theorem sub583_15_8 : checkIds [454] = true := by decide +kernel
private theorem sub583_15_9 : checkIds [521] = true := by decide +kernel
private theorem sub583_15_10 : checkIds [535] = true := by decide +kernel
private theorem sub583_15_11 : checkIds [559] = true := by decide +kernel
private theorem sub583_15_12 : checkIds [604] = true := by decide +kernel

theorem shard583_15_ok : checkIds shardIds583_15 = true :=
  checkIds_append (checkIds_append (checkIds_append (checkIds_append (checkIds_append (checkIds_append (checkIds_append (checkIds_append (checkIds_append (checkIds_append (checkIds_append (checkIds_append (sub583_15_0) sub583_15_1) sub583_15_2) sub583_15_3) sub583_15_4) sub583_15_5) sub583_15_6) sub583_15_7) sub583_15_8) sub583_15_9) sub583_15_10) sub583_15_11) sub583_15_12

end PureCerts583
