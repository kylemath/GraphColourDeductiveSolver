import FastTangleData633

/-! # PureCerts586_12 (20 active-586 configs, RAM-isolated `SingleRuleK3.K3Prog` + Kempe) -/

namespace PureCerts586
open FastTangleData633

set_option maxRecDepth 2000000
set_option maxHeartbeats 0

def shardIds586_12 : List Nat := [30, 39] ++ [87] ++ [89, 154] ++ [170] ++ [199] ++ [224] ++ [271] ++ [292] ++ [323, 338, 357] ++ [397] ++ [414] ++ [448] ++ [517] ++ [527] ++ [532] ++ [601]

private theorem sub586_12_0 : checkIds [30, 39] = true := by decide +kernel
private theorem sub586_12_1 : checkIds [87] = true := by decide +kernel
private theorem sub586_12_2 : checkIds [89, 154] = true := by decide +kernel
private theorem sub586_12_3 : checkIds [170] = true := by decide +kernel
private theorem sub586_12_4 : checkIds [199] = true := by decide +kernel
private theorem sub586_12_5 : checkIds [224] = true := by decide +kernel
private theorem sub586_12_6 : checkIds [271] = true := by decide +kernel
private theorem sub586_12_7 : checkIds [292] = true := by decide +kernel
private theorem sub586_12_8 : checkIds [323, 338, 357] = true := by decide +kernel
private theorem sub586_12_9 : checkIds [397] = true := by decide +kernel
private theorem sub586_12_10 : checkIds [414] = true := by decide +kernel
private theorem sub586_12_11 : checkIds [448] = true := by decide +kernel
private theorem sub586_12_12 : checkIds [517] = true := by decide +kernel
private theorem sub586_12_13 : checkIds [527] = true := by decide +kernel
private theorem sub586_12_14 : checkIds [532] = true := by decide +kernel
private theorem sub586_12_15 : checkIds [601] = true := by decide +kernel

theorem shard586_12_ok : checkIds shardIds586_12 = true :=
  checkIds_append (checkIds_append (checkIds_append (checkIds_append (checkIds_append (checkIds_append (checkIds_append (checkIds_append (checkIds_append (checkIds_append (checkIds_append (checkIds_append (checkIds_append (checkIds_append (checkIds_append (sub586_12_0) sub586_12_1) sub586_12_2) sub586_12_3) sub586_12_4) sub586_12_5) sub586_12_6) sub586_12_7) sub586_12_8) sub586_12_9) sub586_12_10) sub586_12_11) sub586_12_12) sub586_12_13) sub586_12_14) sub586_12_15

end PureCerts586
