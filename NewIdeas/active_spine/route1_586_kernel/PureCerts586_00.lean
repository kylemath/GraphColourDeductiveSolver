import FastTangleData633

/-! # PureCerts586_00 (16 active-586 configs, RAM-isolated `SingleRuleK3.K3Prog` + Kempe) -/

namespace PureCerts586
open FastTangleData633

set_option maxRecDepth 2000000
set_option maxHeartbeats 0

def shardIds586_00 : List Nat := [68] ++ [109] ++ [141, 257] ++ [258] ++ [279] ++ [312] ++ [390] ++ [399] ++ [450] ++ [474] ++ [504] ++ [571] ++ [583] ++ [596] ++ [605]

private theorem sub586_00_0 : checkIds [68] = true := by decide +kernel
private theorem sub586_00_1 : checkIds [109] = true := by decide +kernel
private theorem sub586_00_2 : checkIds [141, 257] = true := by decide +kernel
private theorem sub586_00_3 : checkIds [258] = true := by decide +kernel
private theorem sub586_00_4 : checkIds [279] = true := by decide +kernel
private theorem sub586_00_5 : checkIds [312] = true := by decide +kernel
private theorem sub586_00_6 : checkIds [390] = true := by decide +kernel
private theorem sub586_00_7 : checkIds [399] = true := by decide +kernel
private theorem sub586_00_8 : checkIds [450] = true := by decide +kernel
private theorem sub586_00_9 : checkIds [474] = true := by decide +kernel
private theorem sub586_00_10 : checkIds [504] = true := by decide +kernel
private theorem sub586_00_11 : checkIds [571] = true := by decide +kernel
private theorem sub586_00_12 : checkIds [583] = true := by decide +kernel
private theorem sub586_00_13 : checkIds [596] = true := by decide +kernel
private theorem sub586_00_14 : checkIds [605] = true := by decide +kernel

theorem shard586_00_ok : checkIds shardIds586_00 = true :=
  checkIds_append (checkIds_append (checkIds_append (checkIds_append (checkIds_append (checkIds_append (checkIds_append (checkIds_append (checkIds_append (checkIds_append (checkIds_append (checkIds_append (checkIds_append (checkIds_append (sub586_00_0) sub586_00_1) sub586_00_2) sub586_00_3) sub586_00_4) sub586_00_5) sub586_00_6) sub586_00_7) sub586_00_8) sub586_00_9) sub586_00_10) sub586_00_11) sub586_00_12) sub586_00_13) sub586_00_14

end PureCerts586
