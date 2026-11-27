import FastTangleData633

/-! # PureCerts01 (16 configs, RAM-isolated `SingleRuleK3.K3Prog` + Kempe) -/

namespace PureCerts633
open FastTangleData633

set_option maxRecDepth 2000000
set_option maxHeartbeats 0

def shardIds_01 : List Nat := [72, 142] ++ [202] ++ [259] ++ [280] ++ [313] ++ [342, 391] ++ [435] ++ [451] ++ [475] ++ [505] ++ [582] ++ [584] ++ [609] ++ [612]

private theorem sub_01_0 : checkIds [72, 142] = true := by decide +kernel
private theorem sub_01_1 : checkIds [202] = true := by decide +kernel
private theorem sub_01_2 : checkIds [259] = true := by decide +kernel
private theorem sub_01_3 : checkIds [280] = true := by decide +kernel
private theorem sub_01_4 : checkIds [313] = true := by decide +kernel
private theorem sub_01_5 : checkIds [342, 391] = true := by decide +kernel
private theorem sub_01_6 : checkIds [435] = true := by decide +kernel
private theorem sub_01_7 : checkIds [451] = true := by decide +kernel
private theorem sub_01_8 : checkIds [475] = true := by decide +kernel
private theorem sub_01_9 : checkIds [505] = true := by decide +kernel
private theorem sub_01_10 : checkIds [582] = true := by decide +kernel
private theorem sub_01_11 : checkIds [584] = true := by decide +kernel
private theorem sub_01_12 : checkIds [609] = true := by decide +kernel
private theorem sub_01_13 : checkIds [612] = true := by decide +kernel

theorem shard_01_ok : checkIds shardIds_01 = true :=
  checkIds_append (checkIds_append (checkIds_append (checkIds_append (checkIds_append (checkIds_append (checkIds_append (checkIds_append (checkIds_append (checkIds_append (checkIds_append (checkIds_append (checkIds_append (sub_01_0) sub_01_1) sub_01_2) sub_01_3) sub_01_4) sub_01_5) sub_01_6) sub_01_7) sub_01_8) sub_01_9) sub_01_10) sub_01_11) sub_01_12) sub_01_13

end PureCerts633
