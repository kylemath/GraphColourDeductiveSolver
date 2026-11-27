import FastTangleData633

/-! # PureCerts15 (21 configs, RAM-isolated `SingleRuleK3.K3Prog` + Kempe) -/

namespace PureCerts633
open FastTangleData633

set_option maxRecDepth 2000000
set_option maxHeartbeats 0

def shardIds_15 : List Nat := [4, 33, 42, 93] ++ [95] ++ [118, 157] ++ [179] ++ [204] ++ [227] ++ [274] ++ [295] ++ [341, 360, 417] ++ [454] ++ [485] ++ [521] ++ [535] ++ [559] ++ [604]

private theorem sub_15_0 : checkIds [4, 33, 42, 93] = true := by decide +kernel
private theorem sub_15_1 : checkIds [95] = true := by decide +kernel
private theorem sub_15_2 : checkIds [118, 157] = true := by decide +kernel
private theorem sub_15_3 : checkIds [179] = true := by decide +kernel
private theorem sub_15_4 : checkIds [204] = true := by decide +kernel
private theorem sub_15_5 : checkIds [227] = true := by decide +kernel
private theorem sub_15_6 : checkIds [274] = true := by decide +kernel
private theorem sub_15_7 : checkIds [295] = true := by decide +kernel
private theorem sub_15_8 : checkIds [341, 360, 417] = true := by decide +kernel
private theorem sub_15_9 : checkIds [454] = true := by decide +kernel
private theorem sub_15_10 : checkIds [485] = true := by decide +kernel
private theorem sub_15_11 : checkIds [521] = true := by decide +kernel
private theorem sub_15_12 : checkIds [535] = true := by decide +kernel
private theorem sub_15_13 : checkIds [559] = true := by decide +kernel
private theorem sub_15_14 : checkIds [604] = true := by decide +kernel

theorem shard_15_ok : checkIds shardIds_15 = true :=
  checkIds_append (checkIds_append (checkIds_append (checkIds_append (checkIds_append (checkIds_append (checkIds_append (checkIds_append (checkIds_append (checkIds_append (checkIds_append (checkIds_append (checkIds_append (checkIds_append (sub_15_0) sub_15_1) sub_15_2) sub_15_3) sub_15_4) sub_15_5) sub_15_6) sub_15_7) sub_15_8) sub_15_9) sub_15_10) sub_15_11) sub_15_12) sub_15_13) sub_15_14

end PureCerts633
