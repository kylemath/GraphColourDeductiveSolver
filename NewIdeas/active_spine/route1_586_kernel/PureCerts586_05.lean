import FastTangleData633

/-! # PureCerts586_05 (16 active-586 configs, RAM-isolated `SingleRuleK3.K3Prog` + Kempe) -/

namespace PureCerts586
open FastTangleData633

set_option maxRecDepth 2000000
set_option maxHeartbeats 0

def shardIds586_05 : List Nat := [5, 10, 78, 146] ++ [215] ++ [263] ++ [285] ++ [347, 407] ++ [439] ++ [464] ++ [479] ++ [510] ++ [588] ++ [618] ++ [632]

private theorem sub586_05_0 : checkIds [5, 10, 78, 146] = true := by decide +kernel
private theorem sub586_05_1 : checkIds [215] = true := by decide +kernel
private theorem sub586_05_2 : checkIds [263] = true := by decide +kernel
private theorem sub586_05_3 : checkIds [285] = true := by decide +kernel
private theorem sub586_05_4 : checkIds [347, 407] = true := by decide +kernel
private theorem sub586_05_5 : checkIds [439] = true := by decide +kernel
private theorem sub586_05_6 : checkIds [464] = true := by decide +kernel
private theorem sub586_05_7 : checkIds [479] = true := by decide +kernel
private theorem sub586_05_8 : checkIds [510] = true := by decide +kernel
private theorem sub586_05_9 : checkIds [588] = true := by decide +kernel
private theorem sub586_05_10 : checkIds [618] = true := by decide +kernel
private theorem sub586_05_11 : checkIds [632] = true := by decide +kernel

theorem shard586_05_ok : checkIds shardIds586_05 = true :=
  checkIds_append (checkIds_append (checkIds_append (checkIds_append (checkIds_append (checkIds_append (checkIds_append (checkIds_append (checkIds_append (checkIds_append (checkIds_append (sub586_05_0) sub586_05_1) sub586_05_2) sub586_05_3) sub586_05_4) sub586_05_5) sub586_05_6) sub586_05_7) sub586_05_8) sub586_05_9) sub586_05_10) sub586_05_11

end PureCerts586
