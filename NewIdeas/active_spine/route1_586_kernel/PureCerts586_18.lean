import FastTangleData633

/-! # PureCerts586_18 (17 active-586 configs, RAM-isolated `SingleRuleK3.K3Prog` + Kempe) -/

namespace PureCerts586
open FastTangleData633

set_option maxRecDepth 2000000
set_option maxHeartbeats 0

def shardIds586_18 : List Nat := [1, 36, 48, 98] ++ [102] ++ [121, 173] ++ [230] ++ [354, 364] ++ [372] ++ [420] ++ [457] ++ [488] ++ [525] ++ [542] ++ [573]

private theorem sub586_18_0 : checkIds [1, 36, 48, 98] = true := by decide +kernel
private theorem sub586_18_1 : checkIds [102] = true := by decide +kernel
private theorem sub586_18_2 : checkIds [121, 173] = true := by decide +kernel
private theorem sub586_18_3 : checkIds [230] = true := by decide +kernel
private theorem sub586_18_4 : checkIds [354, 364] = true := by decide +kernel
private theorem sub586_18_5 : checkIds [372] = true := by decide +kernel
private theorem sub586_18_6 : checkIds [420] = true := by decide +kernel
private theorem sub586_18_7 : checkIds [457] = true := by decide +kernel
private theorem sub586_18_8 : checkIds [488] = true := by decide +kernel
private theorem sub586_18_9 : checkIds [525] = true := by decide +kernel
private theorem sub586_18_10 : checkIds [542] = true := by decide +kernel
private theorem sub586_18_11 : checkIds [573] = true := by decide +kernel

theorem shard586_18_ok : checkIds shardIds586_18 = true :=
  checkIds_append (checkIds_append (checkIds_append (checkIds_append (checkIds_append (checkIds_append (checkIds_append (checkIds_append (checkIds_append (checkIds_append (checkIds_append (sub586_18_0) sub586_18_1) sub586_18_2) sub586_18_3) sub586_18_4) sub586_18_5) sub586_18_6) sub586_18_7) sub586_18_8) sub586_18_9) sub586_18_10) sub586_18_11

end PureCerts586
