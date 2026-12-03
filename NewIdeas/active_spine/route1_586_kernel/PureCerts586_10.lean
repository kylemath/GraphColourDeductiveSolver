import FastTangleData633

/-! # PureCerts586_10 (18 active-586 configs, RAM-isolated `SingleRuleK3.K3Prog` + Kempe) -/

namespace PureCerts586
open FastTangleData633

set_option maxRecDepth 2000000
set_option maxHeartbeats 0

def shardIds586_10 : List Nat := [20, 26, 28] ++ [82] ++ [85, 104, 152] ++ [168] ++ [222] ++ [268] ++ [290] ++ [322] ++ [336, 355, 412] ++ [446] ++ [507] ++ [595]

private theorem sub586_10_0 : checkIds [20, 26, 28] = true := by decide +kernel
private theorem sub586_10_1 : checkIds [82] = true := by decide +kernel
private theorem sub586_10_2 : checkIds [85, 104, 152] = true := by decide +kernel
private theorem sub586_10_3 : checkIds [168] = true := by decide +kernel
private theorem sub586_10_4 : checkIds [222] = true := by decide +kernel
private theorem sub586_10_5 : checkIds [268] = true := by decide +kernel
private theorem sub586_10_6 : checkIds [290] = true := by decide +kernel
private theorem sub586_10_7 : checkIds [322] = true := by decide +kernel
private theorem sub586_10_8 : checkIds [336, 355, 412] = true := by decide +kernel
private theorem sub586_10_9 : checkIds [446] = true := by decide +kernel
private theorem sub586_10_10 : checkIds [507] = true := by decide +kernel
private theorem sub586_10_11 : checkIds [595] = true := by decide +kernel

theorem shard586_10_ok : checkIds shardIds586_10 = true :=
  checkIds_append (checkIds_append (checkIds_append (checkIds_append (checkIds_append (checkIds_append (checkIds_append (checkIds_append (checkIds_append (checkIds_append (checkIds_append (sub586_10_0) sub586_10_1) sub586_10_2) sub586_10_3) sub586_10_4) sub586_10_5) sub586_10_6) sub586_10_7) sub586_10_8) sub586_10_9) sub586_10_10) sub586_10_11

end PureCerts586
