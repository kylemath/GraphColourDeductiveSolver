import FastTangleData633

/-! # PureCerts586_26 (18 active-586 configs, RAM-isolated `SingleRuleK3.K3Prog` + Kempe) -/

namespace PureCerts586
open FastTangleData633

set_option maxRecDepth 2000000
set_option maxHeartbeats 0

def shardIds586_26 : List Nat := [56, 116, 132, 135] ++ [190] ++ [239] ++ [244] ++ [251] ++ [306] ++ [375] ++ [383] ++ [424, 431] ++ [468] ++ [498] ++ [544] ++ [581] ++ [628]

private theorem sub586_26_0 : checkIds [56, 116, 132, 135] = true := by decide +kernel
private theorem sub586_26_1 : checkIds [190] = true := by decide +kernel
private theorem sub586_26_2 : checkIds [239] = true := by decide +kernel
private theorem sub586_26_3 : checkIds [244] = true := by decide +kernel
private theorem sub586_26_4 : checkIds [251] = true := by decide +kernel
private theorem sub586_26_5 : checkIds [306] = true := by decide +kernel
private theorem sub586_26_6 : checkIds [375] = true := by decide +kernel
private theorem sub586_26_7 : checkIds [383] = true := by decide +kernel
private theorem sub586_26_8 : checkIds [424, 431] = true := by decide +kernel
private theorem sub586_26_9 : checkIds [468] = true := by decide +kernel
private theorem sub586_26_10 : checkIds [498] = true := by decide +kernel
private theorem sub586_26_11 : checkIds [544] = true := by decide +kernel
private theorem sub586_26_12 : checkIds [581] = true := by decide +kernel
private theorem sub586_26_13 : checkIds [628] = true := by decide +kernel

theorem shard586_26_ok : checkIds shardIds586_26 = true :=
  checkIds_append (checkIds_append (checkIds_append (checkIds_append (checkIds_append (checkIds_append (checkIds_append (checkIds_append (checkIds_append (checkIds_append (checkIds_append (checkIds_append (checkIds_append (sub586_26_0) sub586_26_1) sub586_26_2) sub586_26_3) sub586_26_4) sub586_26_5) sub586_26_6) sub586_26_7) sub586_26_8) sub586_26_9) sub586_26_10) sub586_26_11) sub586_26_12) sub586_26_13

end PureCerts586
