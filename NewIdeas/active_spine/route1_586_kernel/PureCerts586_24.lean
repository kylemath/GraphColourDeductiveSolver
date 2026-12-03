import FastTangleData633

/-! # PureCerts586_24 (20 active-586 configs, RAM-isolated `SingleRuleK3.K3Prog` + Kempe) -/

namespace PureCerts586
open FastTangleData633

set_option maxRecDepth 2000000
set_option maxHeartbeats 0

def shardIds586_24 : List Nat := [54, 111, 130, 133] ++ [159] ++ [188] ++ [219] ++ [237] ++ [242] ++ [304] ++ [371] ++ [380] ++ [404, 429] ++ [466] ++ [496] ++ [538] ++ [549] ++ [579] ++ [626]

private theorem sub586_24_0 : checkIds [54, 111, 130, 133] = true := by decide +kernel
private theorem sub586_24_1 : checkIds [159] = true := by decide +kernel
private theorem sub586_24_2 : checkIds [188] = true := by decide +kernel
private theorem sub586_24_3 : checkIds [219] = true := by decide +kernel
private theorem sub586_24_4 : checkIds [237] = true := by decide +kernel
private theorem sub586_24_5 : checkIds [242] = true := by decide +kernel
private theorem sub586_24_6 : checkIds [304] = true := by decide +kernel
private theorem sub586_24_7 : checkIds [371] = true := by decide +kernel
private theorem sub586_24_8 : checkIds [380] = true := by decide +kernel
private theorem sub586_24_9 : checkIds [404, 429] = true := by decide +kernel
private theorem sub586_24_10 : checkIds [466] = true := by decide +kernel
private theorem sub586_24_11 : checkIds [496] = true := by decide +kernel
private theorem sub586_24_12 : checkIds [538] = true := by decide +kernel
private theorem sub586_24_13 : checkIds [549] = true := by decide +kernel
private theorem sub586_24_14 : checkIds [579] = true := by decide +kernel
private theorem sub586_24_15 : checkIds [626] = true := by decide +kernel

theorem shard586_24_ok : checkIds shardIds586_24 = true :=
  checkIds_append (checkIds_append (checkIds_append (checkIds_append (checkIds_append (checkIds_append (checkIds_append (checkIds_append (checkIds_append (checkIds_append (checkIds_append (checkIds_append (checkIds_append (checkIds_append (checkIds_append (sub586_24_0) sub586_24_1) sub586_24_2) sub586_24_3) sub586_24_4) sub586_24_5) sub586_24_6) sub586_24_7) sub586_24_8) sub586_24_9) sub586_24_10) sub586_24_11) sub586_24_12) sub586_24_13) sub586_24_14) sub586_24_15

end PureCerts586
