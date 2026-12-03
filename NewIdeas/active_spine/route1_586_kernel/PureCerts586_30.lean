import FastTangleData633

/-! # PureCerts586_30 (22 active-586 configs, RAM-isolated `SingleRuleK3.K3Prog` + Kempe) -/

namespace PureCerts586
open FastTangleData633

set_option maxRecDepth 2000000
set_option maxHeartbeats 0

def shardIds586_30 : List Nat := [21, 60, 63, 66, 139] ++ [165] ++ [194] ++ [249] ++ [255] ++ [277] ++ [310] ++ [327, 330, 388] ++ [395] ++ [441] ++ [472] ++ [502] ++ [562] ++ [564] ++ [569, 598]

private theorem sub586_30_0 : checkIds [21, 60, 63, 66, 139] = true := by decide +kernel
private theorem sub586_30_1 : checkIds [165] = true := by decide +kernel
private theorem sub586_30_2 : checkIds [194] = true := by decide +kernel
private theorem sub586_30_3 : checkIds [249] = true := by decide +kernel
private theorem sub586_30_4 : checkIds [255] = true := by decide +kernel
private theorem sub586_30_5 : checkIds [277] = true := by decide +kernel
private theorem sub586_30_6 : checkIds [310] = true := by decide +kernel
private theorem sub586_30_7 : checkIds [327, 330, 388] = true := by decide +kernel
private theorem sub586_30_8 : checkIds [395] = true := by decide +kernel
private theorem sub586_30_9 : checkIds [441] = true := by decide +kernel
private theorem sub586_30_10 : checkIds [472] = true := by decide +kernel
private theorem sub586_30_11 : checkIds [502] = true := by decide +kernel
private theorem sub586_30_12 : checkIds [562] = true := by decide +kernel
private theorem sub586_30_13 : checkIds [564] = true := by decide +kernel
private theorem sub586_30_14 : checkIds [569, 598] = true := by decide +kernel

theorem shard586_30_ok : checkIds shardIds586_30 = true :=
  checkIds_append (checkIds_append (checkIds_append (checkIds_append (checkIds_append (checkIds_append (checkIds_append (checkIds_append (checkIds_append (checkIds_append (checkIds_append (checkIds_append (checkIds_append (checkIds_append (sub586_30_0) sub586_30_1) sub586_30_2) sub586_30_3) sub586_30_4) sub586_30_5) sub586_30_6) sub586_30_7) sub586_30_8) sub586_30_9) sub586_30_10) sub586_30_11) sub586_30_12) sub586_30_13) sub586_30_14

end PureCerts586
