import FastTangleData633

/-! # PureCerts586_14 (19 active-586 configs, RAM-isolated `SingleRuleK3.K3Prog` + Kempe) -/

namespace PureCerts586
open FastTangleData633

set_option maxRecDepth 2000000
set_option maxHeartbeats 0

def shardIds586_14 : List Nat := [3, 32, 41, 92] ++ [94] ++ [117, 156] ++ [177] ++ [203] ++ [273] ++ [294] ++ [340, 359] ++ [400] ++ [416] ++ [453] ++ [520] ++ [556] ++ [603]

private theorem sub586_14_0 : checkIds [3, 32, 41, 92] = true := by decide +kernel
private theorem sub586_14_1 : checkIds [94] = true := by decide +kernel
private theorem sub586_14_2 : checkIds [117, 156] = true := by decide +kernel
private theorem sub586_14_3 : checkIds [177] = true := by decide +kernel
private theorem sub586_14_4 : checkIds [203] = true := by decide +kernel
private theorem sub586_14_5 : checkIds [273] = true := by decide +kernel
private theorem sub586_14_6 : checkIds [294] = true := by decide +kernel
private theorem sub586_14_7 : checkIds [340, 359] = true := by decide +kernel
private theorem sub586_14_8 : checkIds [400] = true := by decide +kernel
private theorem sub586_14_9 : checkIds [416] = true := by decide +kernel
private theorem sub586_14_10 : checkIds [453] = true := by decide +kernel
private theorem sub586_14_11 : checkIds [520] = true := by decide +kernel
private theorem sub586_14_12 : checkIds [556] = true := by decide +kernel
private theorem sub586_14_13 : checkIds [603] = true := by decide +kernel

theorem shard586_14_ok : checkIds shardIds586_14 = true :=
  checkIds_append (checkIds_append (checkIds_append (checkIds_append (checkIds_append (checkIds_append (checkIds_append (checkIds_append (checkIds_append (checkIds_append (checkIds_append (checkIds_append (checkIds_append (sub586_14_0) sub586_14_1) sub586_14_2) sub586_14_3) sub586_14_4) sub586_14_5) sub586_14_6) sub586_14_7) sub586_14_8) sub586_14_9) sub586_14_10) sub586_14_11) sub586_14_12) sub586_14_13

end PureCerts586
