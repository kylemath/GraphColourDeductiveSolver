import FastTangleData633

/-! # PureCerts586_04 (15 active-586 configs, RAM-isolated `SingleRuleK3.K3Prog` + Kempe) -/

namespace PureCerts586
open FastTangleData633

set_option maxRecDepth 2000000
set_option maxHeartbeats 0

def shardIds586_04 : List Nat := [9, 75, 145] ++ [262] ++ [283] ++ [346, 406] ++ [438] ++ [462] ++ [478] ++ [509] ++ [566] ++ [587] ++ [617] ++ [623]

private theorem sub586_04_0 : checkIds [9, 75, 145] = true := by decide +kernel
private theorem sub586_04_1 : checkIds [262] = true := by decide +kernel
private theorem sub586_04_2 : checkIds [283] = true := by decide +kernel
private theorem sub586_04_3 : checkIds [346, 406] = true := by decide +kernel
private theorem sub586_04_4 : checkIds [438] = true := by decide +kernel
private theorem sub586_04_5 : checkIds [462] = true := by decide +kernel
private theorem sub586_04_6 : checkIds [478] = true := by decide +kernel
private theorem sub586_04_7 : checkIds [509] = true := by decide +kernel
private theorem sub586_04_8 : checkIds [566] = true := by decide +kernel
private theorem sub586_04_9 : checkIds [587] = true := by decide +kernel
private theorem sub586_04_10 : checkIds [617] = true := by decide +kernel
private theorem sub586_04_11 : checkIds [623] = true := by decide +kernel

theorem shard586_04_ok : checkIds shardIds586_04 = true :=
  checkIds_append (checkIds_append (checkIds_append (checkIds_append (checkIds_append (checkIds_append (checkIds_append (checkIds_append (checkIds_append (checkIds_append (checkIds_append (sub586_04_0) sub586_04_1) sub586_04_2) sub586_04_3) sub586_04_4) sub586_04_5) sub586_04_6) sub586_04_7) sub586_04_8) sub586_04_9) sub586_04_10) sub586_04_11

end PureCerts586
