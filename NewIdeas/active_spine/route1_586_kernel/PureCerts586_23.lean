import FastTangleData633

/-! # PureCerts586_23 (20 active-586 configs, RAM-isolated `SingleRuleK3.K3Prog` + Kempe) -/

namespace PureCerts586
open FastTangleData633

set_option maxRecDepth 2000000
set_option maxHeartbeats 0

def shardIds586_23 : List Nat := [53, 110, 128, 129] ++ [151] ++ [187] ++ [217] ++ [235] ++ [236] ++ [303] ++ [370] ++ [379] ++ [403, 428] ++ [465] ++ [495] ++ [537] ++ [548] ++ [578] ++ [625]

private theorem sub586_23_0 : checkIds [53, 110, 128, 129] = true := by decide +kernel
private theorem sub586_23_1 : checkIds [151] = true := by decide +kernel
private theorem sub586_23_2 : checkIds [187] = true := by decide +kernel
private theorem sub586_23_3 : checkIds [217] = true := by decide +kernel
private theorem sub586_23_4 : checkIds [235] = true := by decide +kernel
private theorem sub586_23_5 : checkIds [236] = true := by decide +kernel
private theorem sub586_23_6 : checkIds [303] = true := by decide +kernel
private theorem sub586_23_7 : checkIds [370] = true := by decide +kernel
private theorem sub586_23_8 : checkIds [379] = true := by decide +kernel
private theorem sub586_23_9 : checkIds [403, 428] = true := by decide +kernel
private theorem sub586_23_10 : checkIds [465] = true := by decide +kernel
private theorem sub586_23_11 : checkIds [495] = true := by decide +kernel
private theorem sub586_23_12 : checkIds [537] = true := by decide +kernel
private theorem sub586_23_13 : checkIds [548] = true := by decide +kernel
private theorem sub586_23_14 : checkIds [578] = true := by decide +kernel
private theorem sub586_23_15 : checkIds [625] = true := by decide +kernel

theorem shard586_23_ok : checkIds shardIds586_23 = true :=
  checkIds_append (checkIds_append (checkIds_append (checkIds_append (checkIds_append (checkIds_append (checkIds_append (checkIds_append (checkIds_append (checkIds_append (checkIds_append (checkIds_append (checkIds_append (checkIds_append (checkIds_append (sub586_23_0) sub586_23_1) sub586_23_2) sub586_23_3) sub586_23_4) sub586_23_5) sub586_23_6) sub586_23_7) sub586_23_8) sub586_23_9) sub586_23_10) sub586_23_11) sub586_23_12) sub586_23_13) sub586_23_14) sub586_23_15

end PureCerts586
