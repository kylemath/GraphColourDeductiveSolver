import FastTangleData633

/-! # PureCerts586_13 (20 active-586 configs, RAM-isolated `SingleRuleK3.K3Prog` + Kempe) -/

namespace PureCerts586
open FastTangleData633

set_option maxRecDepth 2000000
set_option maxHeartbeats 0

def shardIds586_13 : List Nat := [2, 31, 40] ++ [90] ++ [91, 115, 155] ++ [171] ++ [200] ++ [272] ++ [293] ++ [339, 358] ++ [398] ++ [415] ++ [449] ++ [519] ++ [533] ++ [555] ++ [602]

private theorem sub586_13_0 : checkIds [2, 31, 40] = true := by decide +kernel
private theorem sub586_13_1 : checkIds [90] = true := by decide +kernel
private theorem sub586_13_2 : checkIds [91, 115, 155] = true := by decide +kernel
private theorem sub586_13_3 : checkIds [171] = true := by decide +kernel
private theorem sub586_13_4 : checkIds [200] = true := by decide +kernel
private theorem sub586_13_5 : checkIds [272] = true := by decide +kernel
private theorem sub586_13_6 : checkIds [293] = true := by decide +kernel
private theorem sub586_13_7 : checkIds [339, 358] = true := by decide +kernel
private theorem sub586_13_8 : checkIds [398] = true := by decide +kernel
private theorem sub586_13_9 : checkIds [415] = true := by decide +kernel
private theorem sub586_13_10 : checkIds [449] = true := by decide +kernel
private theorem sub586_13_11 : checkIds [519] = true := by decide +kernel
private theorem sub586_13_12 : checkIds [533] = true := by decide +kernel
private theorem sub586_13_13 : checkIds [555] = true := by decide +kernel
private theorem sub586_13_14 : checkIds [602] = true := by decide +kernel

theorem shard586_13_ok : checkIds shardIds586_13 = true :=
  checkIds_append (checkIds_append (checkIds_append (checkIds_append (checkIds_append (checkIds_append (checkIds_append (checkIds_append (checkIds_append (checkIds_append (checkIds_append (checkIds_append (checkIds_append (checkIds_append (sub586_13_0) sub586_13_1) sub586_13_2) sub586_13_3) sub586_13_4) sub586_13_5) sub586_13_6) sub586_13_7) sub586_13_8) sub586_13_9) sub586_13_10) sub586_13_11) sub586_13_12) sub586_13_13) sub586_13_14

end PureCerts586
