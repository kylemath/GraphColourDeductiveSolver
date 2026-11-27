import FastTangleData633

/-! # PureCerts25 (20 configs, RAM-isolated `SingleRuleK3.K3Prog` + Kempe) -/

namespace PureCerts633
open FastTangleData633

set_option maxRecDepth 2000000
set_option maxHeartbeats 0

def shardIds_25 : List Nat := [55, 112, 131, 134] ++ [160] ++ [189] ++ [238] ++ [243] ++ [248] ++ [305] ++ [374] ++ [381] ++ [423, 430] ++ [467] ++ [497] ++ [539] ++ [551] ++ [580] ++ [627]

private theorem sub_25_0 : checkIds [55, 112, 131, 134] = true := by decide +kernel
private theorem sub_25_1 : checkIds [160] = true := by decide +kernel
private theorem sub_25_2 : checkIds [189] = true := by decide +kernel
private theorem sub_25_3 : checkIds [238] = true := by decide +kernel
private theorem sub_25_4 : checkIds [243] = true := by decide +kernel
private theorem sub_25_5 : checkIds [248] = true := by decide +kernel
private theorem sub_25_6 : checkIds [305] = true := by decide +kernel
private theorem sub_25_7 : checkIds [374] = true := by decide +kernel
private theorem sub_25_8 : checkIds [381] = true := by decide +kernel
private theorem sub_25_9 : checkIds [423, 430] = true := by decide +kernel
private theorem sub_25_10 : checkIds [467] = true := by decide +kernel
private theorem sub_25_11 : checkIds [497] = true := by decide +kernel
private theorem sub_25_12 : checkIds [539] = true := by decide +kernel
private theorem sub_25_13 : checkIds [551] = true := by decide +kernel
private theorem sub_25_14 : checkIds [580] = true := by decide +kernel
private theorem sub_25_15 : checkIds [627] = true := by decide +kernel

theorem shard_25_ok : checkIds shardIds_25 = true :=
  checkIds_append (checkIds_append (checkIds_append (checkIds_append (checkIds_append (checkIds_append (checkIds_append (checkIds_append (checkIds_append (checkIds_append (checkIds_append (checkIds_append (checkIds_append (checkIds_append (checkIds_append (sub_25_0) sub_25_1) sub_25_2) sub_25_3) sub_25_4) sub_25_5) sub_25_6) sub_25_7) sub_25_8) sub_25_9) sub_25_10) sub_25_11) sub_25_12) sub_25_13) sub_25_14) sub_25_15

end PureCerts633
