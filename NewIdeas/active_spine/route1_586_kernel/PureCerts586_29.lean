import FastTangleData633

/-! # PureCerts586_29 (20 active-586 configs, RAM-isolated `SingleRuleK3.K3Prog` + Kempe) -/

namespace PureCerts586
open FastTangleData633

set_option maxRecDepth 2000000
set_option maxHeartbeats 0

def shardIds586_29 : List Nat := [59, 62, 65, 138] ++ [164] ++ [193] ++ [247] ++ [254] ++ [276] ++ [309] ++ [326, 329, 387] ++ [394] ++ [434] ++ [501] ++ [558] ++ [561] ++ [568, 597]

private theorem sub586_29_0 : checkIds [59, 62, 65, 138] = true := by decide +kernel
private theorem sub586_29_1 : checkIds [164] = true := by decide +kernel
private theorem sub586_29_2 : checkIds [193] = true := by decide +kernel
private theorem sub586_29_3 : checkIds [247] = true := by decide +kernel
private theorem sub586_29_4 : checkIds [254] = true := by decide +kernel
private theorem sub586_29_5 : checkIds [276] = true := by decide +kernel
private theorem sub586_29_6 : checkIds [309] = true := by decide +kernel
private theorem sub586_29_7 : checkIds [326, 329, 387] = true := by decide +kernel
private theorem sub586_29_8 : checkIds [394] = true := by decide +kernel
private theorem sub586_29_9 : checkIds [434] = true := by decide +kernel
private theorem sub586_29_10 : checkIds [501] = true := by decide +kernel
private theorem sub586_29_11 : checkIds [558] = true := by decide +kernel
private theorem sub586_29_12 : checkIds [561] = true := by decide +kernel
private theorem sub586_29_13 : checkIds [568, 597] = true := by decide +kernel

theorem shard586_29_ok : checkIds shardIds586_29 = true :=
  checkIds_append (checkIds_append (checkIds_append (checkIds_append (checkIds_append (checkIds_append (checkIds_append (checkIds_append (checkIds_append (checkIds_append (checkIds_append (checkIds_append (checkIds_append (sub586_29_0) sub586_29_1) sub586_29_2) sub586_29_3) sub586_29_4) sub586_29_5) sub586_29_6) sub586_29_7) sub586_29_8) sub586_29_9) sub586_29_10) sub586_29_11) sub586_29_12) sub586_29_13

end PureCerts586
