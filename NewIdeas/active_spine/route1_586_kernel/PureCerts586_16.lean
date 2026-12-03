import FastTangleData633

/-! # PureCerts586_16 (21 active-586 configs, RAM-isolated `SingleRuleK3.K3Prog` + Kempe) -/

namespace PureCerts586
open FastTangleData633

set_option maxRecDepth 2000000
set_option maxHeartbeats 0

def shardIds586_16 : List Nat := [7, 34, 43, 96] ++ [100] ++ [119, 158] ++ [180] ++ [205] ++ [228] ++ [275] ++ [296] ++ [348, 361, 418] ++ [455] ++ [486] ++ [523] ++ [540] ++ [560] ++ [606]

private theorem sub586_16_0 : checkIds [7, 34, 43, 96] = true := by decide +kernel
private theorem sub586_16_1 : checkIds [100] = true := by decide +kernel
private theorem sub586_16_2 : checkIds [119, 158] = true := by decide +kernel
private theorem sub586_16_3 : checkIds [180] = true := by decide +kernel
private theorem sub586_16_4 : checkIds [205] = true := by decide +kernel
private theorem sub586_16_5 : checkIds [228] = true := by decide +kernel
private theorem sub586_16_6 : checkIds [275] = true := by decide +kernel
private theorem sub586_16_7 : checkIds [296] = true := by decide +kernel
private theorem sub586_16_8 : checkIds [348, 361, 418] = true := by decide +kernel
private theorem sub586_16_9 : checkIds [455] = true := by decide +kernel
private theorem sub586_16_10 : checkIds [486] = true := by decide +kernel
private theorem sub586_16_11 : checkIds [523] = true := by decide +kernel
private theorem sub586_16_12 : checkIds [540] = true := by decide +kernel
private theorem sub586_16_13 : checkIds [560] = true := by decide +kernel
private theorem sub586_16_14 : checkIds [606] = true := by decide +kernel

theorem shard586_16_ok : checkIds shardIds586_16 = true :=
  checkIds_append (checkIds_append (checkIds_append (checkIds_append (checkIds_append (checkIds_append (checkIds_append (checkIds_append (checkIds_append (checkIds_append (checkIds_append (checkIds_append (checkIds_append (checkIds_append (sub586_16_0) sub586_16_1) sub586_16_2) sub586_16_3) sub586_16_4) sub586_16_5) sub586_16_6) sub586_16_7) sub586_16_8) sub586_16_9) sub586_16_10) sub586_16_11) sub586_16_12) sub586_16_13) sub586_16_14

end PureCerts586
