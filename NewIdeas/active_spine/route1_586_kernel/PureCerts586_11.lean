import FastTangleData633

/-! # PureCerts586_11 (21 active-586 configs, RAM-isolated `SingleRuleK3.K3Prog` + Kempe) -/

namespace PureCerts586
open FastTangleData633

set_option maxRecDepth 2000000
set_option maxHeartbeats 0

def shardIds586_11 : List Nat := [29, 37, 38] ++ [86] ++ [88, 113, 153] ++ [169] ++ [198] ++ [223] ++ [270] ++ [291] ++ [337, 356] ++ [393] ++ [413] ++ [447] ++ [514] ++ [522] ++ [531] ++ [600]

private theorem sub586_11_0 : checkIds [29, 37, 38] = true := by decide +kernel
private theorem sub586_11_1 : checkIds [86] = true := by decide +kernel
private theorem sub586_11_2 : checkIds [88, 113, 153] = true := by decide +kernel
private theorem sub586_11_3 : checkIds [169] = true := by decide +kernel
private theorem sub586_11_4 : checkIds [198] = true := by decide +kernel
private theorem sub586_11_5 : checkIds [223] = true := by decide +kernel
private theorem sub586_11_6 : checkIds [270] = true := by decide +kernel
private theorem sub586_11_7 : checkIds [291] = true := by decide +kernel
private theorem sub586_11_8 : checkIds [337, 356] = true := by decide +kernel
private theorem sub586_11_9 : checkIds [393] = true := by decide +kernel
private theorem sub586_11_10 : checkIds [413] = true := by decide +kernel
private theorem sub586_11_11 : checkIds [447] = true := by decide +kernel
private theorem sub586_11_12 : checkIds [514] = true := by decide +kernel
private theorem sub586_11_13 : checkIds [522] = true := by decide +kernel
private theorem sub586_11_14 : checkIds [531] = true := by decide +kernel
private theorem sub586_11_15 : checkIds [600] = true := by decide +kernel

theorem shard586_11_ok : checkIds shardIds586_11 = true :=
  checkIds_append (checkIds_append (checkIds_append (checkIds_append (checkIds_append (checkIds_append (checkIds_append (checkIds_append (checkIds_append (checkIds_append (checkIds_append (checkIds_append (checkIds_append (checkIds_append (checkIds_append (sub586_11_0) sub586_11_1) sub586_11_2) sub586_11_3) sub586_11_4) sub586_11_5) sub586_11_6) sub586_11_7) sub586_11_8) sub586_11_9) sub586_11_10) sub586_11_11) sub586_11_12) sub586_11_13) sub586_11_14) sub586_11_15

end PureCerts586
