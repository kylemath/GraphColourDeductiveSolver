import FastTangleData633

/-! # PureCerts586_31 (20 active-586 configs, RAM-isolated `SingleRuleK3.K3Prog` + Kempe) -/

namespace PureCerts586
open FastTangleData633

set_option maxRecDepth 2000000
set_option maxHeartbeats 0

def shardIds586_31 : List Nat := [61, 64, 67, 69, 140] ++ [195] ++ [250] ++ [256] ++ [311] ++ [328, 331, 389] ++ [396] ++ [442] ++ [473] ++ [503] ++ [563] ++ [565] ++ [570, 599]

private theorem sub586_31_0 : checkIds [61, 64, 67, 69, 140] = true := by decide +kernel
private theorem sub586_31_1 : checkIds [195] = true := by decide +kernel
private theorem sub586_31_2 : checkIds [250] = true := by decide +kernel
private theorem sub586_31_3 : checkIds [256] = true := by decide +kernel
private theorem sub586_31_4 : checkIds [311] = true := by decide +kernel
private theorem sub586_31_5 : checkIds [328, 331, 389] = true := by decide +kernel
private theorem sub586_31_6 : checkIds [396] = true := by decide +kernel
private theorem sub586_31_7 : checkIds [442] = true := by decide +kernel
private theorem sub586_31_8 : checkIds [473] = true := by decide +kernel
private theorem sub586_31_9 : checkIds [503] = true := by decide +kernel
private theorem sub586_31_10 : checkIds [563] = true := by decide +kernel
private theorem sub586_31_11 : checkIds [565] = true := by decide +kernel
private theorem sub586_31_12 : checkIds [570, 599] = true := by decide +kernel

theorem shard586_31_ok : checkIds shardIds586_31 = true :=
  checkIds_append (checkIds_append (checkIds_append (checkIds_append (checkIds_append (checkIds_append (checkIds_append (checkIds_append (checkIds_append (checkIds_append (checkIds_append (checkIds_append (sub586_31_0) sub586_31_1) sub586_31_2) sub586_31_3) sub586_31_4) sub586_31_5) sub586_31_6) sub586_31_7) sub586_31_8) sub586_31_9) sub586_31_10) sub586_31_11) sub586_31_12

end PureCerts586
