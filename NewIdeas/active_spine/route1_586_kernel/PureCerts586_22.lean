import FastTangleData633

/-! # PureCerts586_22 (16 active-586 configs, RAM-isolated `SingleRuleK3.K3Prog` + Kempe) -/

namespace PureCerts586
open FastTangleData633

set_option maxRecDepth 2000000
set_option maxHeartbeats 0

def shardIds586_22 : List Nat := [52, 76] ++ [125, 127, 178] ++ [186] ++ [213] ++ [234] ++ [369] ++ [402, 427] ++ [463] ++ [494] ++ [536] ++ [577] ++ [624]

private theorem sub586_22_0 : checkIds [52, 76] = true := by decide +kernel
private theorem sub586_22_1 : checkIds [125, 127, 178] = true := by decide +kernel
private theorem sub586_22_2 : checkIds [186] = true := by decide +kernel
private theorem sub586_22_3 : checkIds [213] = true := by decide +kernel
private theorem sub586_22_4 : checkIds [234] = true := by decide +kernel
private theorem sub586_22_5 : checkIds [369] = true := by decide +kernel
private theorem sub586_22_6 : checkIds [402, 427] = true := by decide +kernel
private theorem sub586_22_7 : checkIds [463] = true := by decide +kernel
private theorem sub586_22_8 : checkIds [494] = true := by decide +kernel
private theorem sub586_22_9 : checkIds [536] = true := by decide +kernel
private theorem sub586_22_10 : checkIds [577] = true := by decide +kernel
private theorem sub586_22_11 : checkIds [624] = true := by decide +kernel

theorem shard586_22_ok : checkIds shardIds586_22 = true :=
  checkIds_append (checkIds_append (checkIds_append (checkIds_append (checkIds_append (checkIds_append (checkIds_append (checkIds_append (checkIds_append (checkIds_append (checkIds_append (sub586_22_0) sub586_22_1) sub586_22_2) sub586_22_3) sub586_22_4) sub586_22_5) sub586_22_6) sub586_22_7) sub586_22_8) sub586_22_9) sub586_22_10) sub586_22_11

end PureCerts586
