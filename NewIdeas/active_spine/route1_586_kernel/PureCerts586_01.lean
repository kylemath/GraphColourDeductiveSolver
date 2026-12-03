import FastTangleData633

/-! # PureCerts586_01 (15 active-586 configs, RAM-isolated `SingleRuleK3.K3Prog` + Kempe) -/

namespace PureCerts586
open FastTangleData633

set_option maxRecDepth 2000000
set_option maxHeartbeats 0

def shardIds586_01 : List Nat := [72, 142] ++ [202] ++ [259] ++ [280] ++ [313] ++ [342, 391] ++ [435] ++ [451] ++ [475] ++ [582] ++ [584] ++ [609] ++ [612]

private theorem sub586_01_0 : checkIds [72, 142] = true := by decide +kernel
private theorem sub586_01_1 : checkIds [202] = true := by decide +kernel
private theorem sub586_01_2 : checkIds [259] = true := by decide +kernel
private theorem sub586_01_3 : checkIds [280] = true := by decide +kernel
private theorem sub586_01_4 : checkIds [313] = true := by decide +kernel
private theorem sub586_01_5 : checkIds [342, 391] = true := by decide +kernel
private theorem sub586_01_6 : checkIds [435] = true := by decide +kernel
private theorem sub586_01_7 : checkIds [451] = true := by decide +kernel
private theorem sub586_01_8 : checkIds [475] = true := by decide +kernel
private theorem sub586_01_9 : checkIds [582] = true := by decide +kernel
private theorem sub586_01_10 : checkIds [584] = true := by decide +kernel
private theorem sub586_01_11 : checkIds [609] = true := by decide +kernel
private theorem sub586_01_12 : checkIds [612] = true := by decide +kernel

theorem shard586_01_ok : checkIds shardIds586_01 = true :=
  checkIds_append (checkIds_append (checkIds_append (checkIds_append (checkIds_append (checkIds_append (checkIds_append (checkIds_append (checkIds_append (checkIds_append (checkIds_append (checkIds_append (sub586_01_0) sub586_01_1) sub586_01_2) sub586_01_3) sub586_01_4) sub586_01_5) sub586_01_6) sub586_01_7) sub586_01_8) sub586_01_9) sub586_01_10) sub586_01_11) sub586_01_12

end PureCerts586
