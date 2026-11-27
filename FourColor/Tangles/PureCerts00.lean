import FastTangleData633

/-! # PureCerts00 (16 configs, RAM-isolated `SingleRuleK3.K3Prog` + Kempe) -/

namespace PureCerts633
open FastTangleData633

set_option maxRecDepth 2000000
set_option maxHeartbeats 0

def shardIds_00 : List Nat := [68] ++ [109] ++ [141, 257] ++ [258] ++ [279] ++ [312] ++ [390] ++ [399] ++ [450] ++ [474] ++ [504] ++ [571] ++ [583] ++ [596] ++ [605]

private theorem sub_00_0 : checkIds [68] = true := by decide +kernel
private theorem sub_00_1 : checkIds [109] = true := by decide +kernel
private theorem sub_00_2 : checkIds [141, 257] = true := by decide +kernel
private theorem sub_00_3 : checkIds [258] = true := by decide +kernel
private theorem sub_00_4 : checkIds [279] = true := by decide +kernel
private theorem sub_00_5 : checkIds [312] = true := by decide +kernel
private theorem sub_00_6 : checkIds [390] = true := by decide +kernel
private theorem sub_00_7 : checkIds [399] = true := by decide +kernel
private theorem sub_00_8 : checkIds [450] = true := by decide +kernel
private theorem sub_00_9 : checkIds [474] = true := by decide +kernel
private theorem sub_00_10 : checkIds [504] = true := by decide +kernel
private theorem sub_00_11 : checkIds [571] = true := by decide +kernel
private theorem sub_00_12 : checkIds [583] = true := by decide +kernel
private theorem sub_00_13 : checkIds [596] = true := by decide +kernel
private theorem sub_00_14 : checkIds [605] = true := by decide +kernel

theorem shard_00_ok : checkIds shardIds_00 = true :=
  checkIds_append (checkIds_append (checkIds_append (checkIds_append (checkIds_append (checkIds_append (checkIds_append (checkIds_append (checkIds_append (checkIds_append (checkIds_append (checkIds_append (checkIds_append (checkIds_append (sub_00_0) sub_00_1) sub_00_2) sub_00_3) sub_00_4) sub_00_5) sub_00_6) sub_00_7) sub_00_8) sub_00_9) sub_00_10) sub_00_11) sub_00_12) sub_00_13) sub_00_14

end PureCerts633
