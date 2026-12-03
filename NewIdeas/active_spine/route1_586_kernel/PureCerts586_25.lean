import FastTangleData633

/-! # PureCerts586_25 (17 active-586 configs, RAM-isolated `SingleRuleK3.K3Prog` + Kempe) -/

namespace PureCerts586
open FastTangleData633

set_option maxRecDepth 2000000
set_option maxHeartbeats 0

def shardIds586_25 : List Nat := [55, 112, 131, 134] ++ [160] ++ [189] ++ [243] ++ [248] ++ [381] ++ [423, 430] ++ [467] ++ [497] ++ [539] ++ [551] ++ [580] ++ [627]

private theorem sub586_25_0 : checkIds [55, 112, 131, 134] = true := by decide +kernel
private theorem sub586_25_1 : checkIds [160] = true := by decide +kernel
private theorem sub586_25_2 : checkIds [189] = true := by decide +kernel
private theorem sub586_25_3 : checkIds [243] = true := by decide +kernel
private theorem sub586_25_4 : checkIds [248] = true := by decide +kernel
private theorem sub586_25_5 : checkIds [381] = true := by decide +kernel
private theorem sub586_25_6 : checkIds [423, 430] = true := by decide +kernel
private theorem sub586_25_7 : checkIds [467] = true := by decide +kernel
private theorem sub586_25_8 : checkIds [497] = true := by decide +kernel
private theorem sub586_25_9 : checkIds [539] = true := by decide +kernel
private theorem sub586_25_10 : checkIds [551] = true := by decide +kernel
private theorem sub586_25_11 : checkIds [580] = true := by decide +kernel
private theorem sub586_25_12 : checkIds [627] = true := by decide +kernel

theorem shard586_25_ok : checkIds shardIds586_25 = true :=
  checkIds_append (checkIds_append (checkIds_append (checkIds_append (checkIds_append (checkIds_append (checkIds_append (checkIds_append (checkIds_append (checkIds_append (checkIds_append (checkIds_append (sub586_25_0) sub586_25_1) sub586_25_2) sub586_25_3) sub586_25_4) sub586_25_5) sub586_25_6) sub586_25_7) sub586_25_8) sub586_25_9) sub586_25_10) sub586_25_11) sub586_25_12

end PureCerts586
