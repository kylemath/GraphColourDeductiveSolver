import FastTangleData633

/-! # PureCerts04 (17 configs, RAM-isolated `SingleRuleK3.K3Prog` + Kempe) -/

namespace PureCerts633
open FastTangleData633

set_option maxRecDepth 2000000
set_option maxHeartbeats 0

def shardIds_04 : List Nat := [9, 75, 145] ++ [214] ++ [262] ++ [283] ++ [316] ++ [346, 406] ++ [438] ++ [462] ++ [478] ++ [509] ++ [566] ++ [587] ++ [617] ++ [623]

private theorem sub_04_0 : checkIds [9, 75, 145] = true := by decide +kernel
private theorem sub_04_1 : checkIds [214] = true := by decide +kernel
private theorem sub_04_2 : checkIds [262] = true := by decide +kernel
private theorem sub_04_3 : checkIds [283] = true := by decide +kernel
private theorem sub_04_4 : checkIds [316] = true := by decide +kernel
private theorem sub_04_5 : checkIds [346, 406] = true := by decide +kernel
private theorem sub_04_6 : checkIds [438] = true := by decide +kernel
private theorem sub_04_7 : checkIds [462] = true := by decide +kernel
private theorem sub_04_8 : checkIds [478] = true := by decide +kernel
private theorem sub_04_9 : checkIds [509] = true := by decide +kernel
private theorem sub_04_10 : checkIds [566] = true := by decide +kernel
private theorem sub_04_11 : checkIds [587] = true := by decide +kernel
private theorem sub_04_12 : checkIds [617] = true := by decide +kernel
private theorem sub_04_13 : checkIds [623] = true := by decide +kernel

theorem shard_04_ok : checkIds shardIds_04 = true :=
  checkIds_append (checkIds_append (checkIds_append (checkIds_append (checkIds_append (checkIds_append (checkIds_append (checkIds_append (checkIds_append (checkIds_append (checkIds_append (checkIds_append (checkIds_append (sub_04_0) sub_04_1) sub_04_2) sub_04_3) sub_04_4) sub_04_5) sub_04_6) sub_04_7) sub_04_8) sub_04_9) sub_04_10) sub_04_11) sub_04_12) sub_04_13

end PureCerts633
