import FastTangleData633

/-! # PureCerts586_17 (20 active-586 configs, RAM-isolated `SingleRuleK3.K3Prog` + Kempe) -/

namespace PureCerts586
open FastTangleData633

set_option maxRecDepth 2000000
set_option maxHeartbeats 0

def shardIds586_17 : List Nat := [23, 35, 46, 97] ++ [101] ++ [120, 172] ++ [181] ++ [207] ++ [229] ++ [284] ++ [297] ++ [349, 363, 419] ++ [456] ++ [524] ++ [541] ++ [572] ++ [607]

private theorem sub586_17_0 : checkIds [23, 35, 46, 97] = true := by decide +kernel
private theorem sub586_17_1 : checkIds [101] = true := by decide +kernel
private theorem sub586_17_2 : checkIds [120, 172] = true := by decide +kernel
private theorem sub586_17_3 : checkIds [181] = true := by decide +kernel
private theorem sub586_17_4 : checkIds [207] = true := by decide +kernel
private theorem sub586_17_5 : checkIds [229] = true := by decide +kernel
private theorem sub586_17_6 : checkIds [284] = true := by decide +kernel
private theorem sub586_17_7 : checkIds [297] = true := by decide +kernel
private theorem sub586_17_8 : checkIds [349, 363, 419] = true := by decide +kernel
private theorem sub586_17_9 : checkIds [456] = true := by decide +kernel
private theorem sub586_17_10 : checkIds [524] = true := by decide +kernel
private theorem sub586_17_11 : checkIds [541] = true := by decide +kernel
private theorem sub586_17_12 : checkIds [572] = true := by decide +kernel
private theorem sub586_17_13 : checkIds [607] = true := by decide +kernel

theorem shard586_17_ok : checkIds shardIds586_17 = true :=
  checkIds_append (checkIds_append (checkIds_append (checkIds_append (checkIds_append (checkIds_append (checkIds_append (checkIds_append (checkIds_append (checkIds_append (checkIds_append (checkIds_append (checkIds_append (sub586_17_0) sub586_17_1) sub586_17_2) sub586_17_3) sub586_17_4) sub586_17_5) sub586_17_6) sub586_17_7) sub586_17_8) sub586_17_9) sub586_17_10) sub586_17_11) sub586_17_12) sub586_17_13

end PureCerts586
