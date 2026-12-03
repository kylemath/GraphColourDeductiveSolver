import FastTangleData633

/-! # PureCerts586_15 (19 active-586 configs, RAM-isolated `SingleRuleK3.K3Prog` + Kempe) -/

namespace PureCerts586
open FastTangleData633

set_option maxRecDepth 2000000
set_option maxHeartbeats 0

def shardIds586_15 : List Nat := [4, 33, 42] ++ [95] ++ [118, 157] ++ [179] ++ [204] ++ [227] ++ [274] ++ [295] ++ [341, 360, 417] ++ [454] ++ [521] ++ [535] ++ [559] ++ [604]

private theorem sub586_15_0 : checkIds [4, 33, 42] = true := by decide +kernel
private theorem sub586_15_1 : checkIds [95] = true := by decide +kernel
private theorem sub586_15_2 : checkIds [118, 157] = true := by decide +kernel
private theorem sub586_15_3 : checkIds [179] = true := by decide +kernel
private theorem sub586_15_4 : checkIds [204] = true := by decide +kernel
private theorem sub586_15_5 : checkIds [227] = true := by decide +kernel
private theorem sub586_15_6 : checkIds [274] = true := by decide +kernel
private theorem sub586_15_7 : checkIds [295] = true := by decide +kernel
private theorem sub586_15_8 : checkIds [341, 360, 417] = true := by decide +kernel
private theorem sub586_15_9 : checkIds [454] = true := by decide +kernel
private theorem sub586_15_10 : checkIds [521] = true := by decide +kernel
private theorem sub586_15_11 : checkIds [535] = true := by decide +kernel
private theorem sub586_15_12 : checkIds [559] = true := by decide +kernel
private theorem sub586_15_13 : checkIds [604] = true := by decide +kernel

theorem shard586_15_ok : checkIds shardIds586_15 = true :=
  checkIds_append (checkIds_append (checkIds_append (checkIds_append (checkIds_append (checkIds_append (checkIds_append (checkIds_append (checkIds_append (checkIds_append (checkIds_append (checkIds_append (checkIds_append (sub586_15_0) sub586_15_1) sub586_15_2) sub586_15_3) sub586_15_4) sub586_15_5) sub586_15_6) sub586_15_7) sub586_15_8) sub586_15_9) sub586_15_10) sub586_15_11) sub586_15_12) sub586_15_13

end PureCerts586
