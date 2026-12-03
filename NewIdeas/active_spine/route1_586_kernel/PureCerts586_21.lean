import FastTangleData633

/-! # PureCerts586_21 (20 active-586 configs, RAM-isolated `SingleRuleK3.K3Prog` + Kempe) -/

namespace PureCerts586
open FastTangleData633

set_option maxRecDepth 2000000
set_option maxHeartbeats 0

def shardIds586_21 : List Nat := [47, 51] ++ [106] ++ [124, 126, 176] ++ [185] ++ [211] ++ [233] ++ [301] ++ [368] ++ [377] ++ [401, 425] ++ [460] ++ [493] ++ [529] ++ [546] ++ [576] ++ [616]

private theorem sub586_21_0 : checkIds [47, 51] = true := by decide +kernel
private theorem sub586_21_1 : checkIds [106] = true := by decide +kernel
private theorem sub586_21_2 : checkIds [124, 126, 176] = true := by decide +kernel
private theorem sub586_21_3 : checkIds [185] = true := by decide +kernel
private theorem sub586_21_4 : checkIds [211] = true := by decide +kernel
private theorem sub586_21_5 : checkIds [233] = true := by decide +kernel
private theorem sub586_21_6 : checkIds [301] = true := by decide +kernel
private theorem sub586_21_7 : checkIds [368] = true := by decide +kernel
private theorem sub586_21_8 : checkIds [377] = true := by decide +kernel
private theorem sub586_21_9 : checkIds [401, 425] = true := by decide +kernel
private theorem sub586_21_10 : checkIds [460] = true := by decide +kernel
private theorem sub586_21_11 : checkIds [493] = true := by decide +kernel
private theorem sub586_21_12 : checkIds [529] = true := by decide +kernel
private theorem sub586_21_13 : checkIds [546] = true := by decide +kernel
private theorem sub586_21_14 : checkIds [576] = true := by decide +kernel
private theorem sub586_21_15 : checkIds [616] = true := by decide +kernel

theorem shard586_21_ok : checkIds shardIds586_21 = true :=
  checkIds_append (checkIds_append (checkIds_append (checkIds_append (checkIds_append (checkIds_append (checkIds_append (checkIds_append (checkIds_append (checkIds_append (checkIds_append (checkIds_append (checkIds_append (checkIds_append (checkIds_append (sub586_21_0) sub586_21_1) sub586_21_2) sub586_21_3) sub586_21_4) sub586_21_5) sub586_21_6) sub586_21_7) sub586_21_8) sub586_21_9) sub586_21_10) sub586_21_11) sub586_21_12) sub586_21_13) sub586_21_14) sub586_21_15

end PureCerts586
