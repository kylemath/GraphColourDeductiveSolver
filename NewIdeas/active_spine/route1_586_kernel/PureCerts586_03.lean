import FastTangleData633

/-! # PureCerts586_03 (17 active-586 configs, RAM-isolated `SingleRuleK3.K3Prog` + Kempe) -/

namespace PureCerts586
open FastTangleData633

set_option maxRecDepth 2000000
set_option maxHeartbeats 0

def shardIds586_03 : List Nat := [8, 74, 144] ++ [212] ++ [261] ++ [282] ++ [315] ++ [343, 345, 405] ++ [437] ++ [461] ++ [477] ++ [508] ++ [586] ++ [614] ++ [622]

private theorem sub586_03_0 : checkIds [8, 74, 144] = true := by decide +kernel
private theorem sub586_03_1 : checkIds [212] = true := by decide +kernel
private theorem sub586_03_2 : checkIds [261] = true := by decide +kernel
private theorem sub586_03_3 : checkIds [282] = true := by decide +kernel
private theorem sub586_03_4 : checkIds [315] = true := by decide +kernel
private theorem sub586_03_5 : checkIds [343, 345, 405] = true := by decide +kernel
private theorem sub586_03_6 : checkIds [437] = true := by decide +kernel
private theorem sub586_03_7 : checkIds [461] = true := by decide +kernel
private theorem sub586_03_8 : checkIds [477] = true := by decide +kernel
private theorem sub586_03_9 : checkIds [508] = true := by decide +kernel
private theorem sub586_03_10 : checkIds [586] = true := by decide +kernel
private theorem sub586_03_11 : checkIds [614] = true := by decide +kernel
private theorem sub586_03_12 : checkIds [622] = true := by decide +kernel

theorem shard586_03_ok : checkIds shardIds586_03 = true :=
  checkIds_append (checkIds_append (checkIds_append (checkIds_append (checkIds_append (checkIds_append (checkIds_append (checkIds_append (checkIds_append (checkIds_append (checkIds_append (checkIds_append (sub586_03_0) sub586_03_1) sub586_03_2) sub586_03_3) sub586_03_4) sub586_03_5) sub586_03_6) sub586_03_7) sub586_03_8) sub586_03_9) sub586_03_10) sub586_03_11) sub586_03_12

end PureCerts586
