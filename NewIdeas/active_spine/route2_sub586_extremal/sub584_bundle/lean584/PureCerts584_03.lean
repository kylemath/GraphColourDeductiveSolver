import FastTangleData633

/-! # PureCerts584_03 (16 active-584 configs, `cid = 315` removed, RAM-isolated `SingleRuleK3.K3Prog` + Kempe) -/

namespace PureCerts584
open FastTangleData633

set_option maxRecDepth 2000000
set_option maxHeartbeats 0

def shardIds584_03 : List Nat := [8, 74, 144] ++ [212] ++ [261] ++ [282] ++ [343, 345, 405] ++ [437] ++ [461] ++ [477] ++ [508] ++ [586] ++ [614] ++ [622]

private theorem sub584_03_0 : checkIds [8, 74, 144] = true := by decide +kernel
private theorem sub584_03_1 : checkIds [212] = true := by decide +kernel
private theorem sub584_03_2 : checkIds [261] = true := by decide +kernel
private theorem sub584_03_3 : checkIds [282] = true := by decide +kernel
private theorem sub584_03_4 : checkIds [343, 345, 405] = true := by decide +kernel
private theorem sub584_03_5 : checkIds [437] = true := by decide +kernel
private theorem sub584_03_6 : checkIds [461] = true := by decide +kernel
private theorem sub584_03_7 : checkIds [477] = true := by decide +kernel
private theorem sub584_03_8 : checkIds [508] = true := by decide +kernel
private theorem sub584_03_9 : checkIds [586] = true := by decide +kernel
private theorem sub584_03_10 : checkIds [614] = true := by decide +kernel
private theorem sub584_03_11 : checkIds [622] = true := by decide +kernel

theorem shard584_03_ok : checkIds shardIds584_03 = true :=
  checkIds_append (checkIds_append (checkIds_append (checkIds_append (checkIds_append (checkIds_append (checkIds_append (checkIds_append (checkIds_append (checkIds_append (checkIds_append (sub584_03_0) sub584_03_1) sub584_03_2) sub584_03_3) sub584_03_4) sub584_03_5) sub584_03_6) sub584_03_7) sub584_03_8) sub584_03_9) sub584_03_10) sub584_03_11

end PureCerts584
