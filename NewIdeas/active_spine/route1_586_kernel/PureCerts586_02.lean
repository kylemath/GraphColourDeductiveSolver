import FastTangleData633

/-! # PureCerts586_02 (14 active-586 configs, RAM-isolated `SingleRuleK3.K3Prog` + Kempe) -/

namespace PureCerts586
open FastTangleData633

set_option maxRecDepth 2000000
set_option maxHeartbeats 0

def shardIds586_02 : List Nat := [73, 143] ++ [206] ++ [260] ++ [314] ++ [344, 392] ++ [452] ++ [476] ++ [506] ++ [585] ++ [610] ++ [613] ++ [621]

private theorem sub586_02_0 : checkIds [73, 143] = true := by decide +kernel
private theorem sub586_02_1 : checkIds [206] = true := by decide +kernel
private theorem sub586_02_2 : checkIds [260] = true := by decide +kernel
private theorem sub586_02_3 : checkIds [314] = true := by decide +kernel
private theorem sub586_02_4 : checkIds [344, 392] = true := by decide +kernel
private theorem sub586_02_5 : checkIds [452] = true := by decide +kernel
private theorem sub586_02_6 : checkIds [476] = true := by decide +kernel
private theorem sub586_02_7 : checkIds [506] = true := by decide +kernel
private theorem sub586_02_8 : checkIds [585] = true := by decide +kernel
private theorem sub586_02_9 : checkIds [610] = true := by decide +kernel
private theorem sub586_02_10 : checkIds [613] = true := by decide +kernel
private theorem sub586_02_11 : checkIds [621] = true := by decide +kernel

theorem shard586_02_ok : checkIds shardIds586_02 = true :=
  checkIds_append (checkIds_append (checkIds_append (checkIds_append (checkIds_append (checkIds_append (checkIds_append (checkIds_append (checkIds_append (checkIds_append (checkIds_append (sub586_02_0) sub586_02_1) sub586_02_2) sub586_02_3) sub586_02_4) sub586_02_5) sub586_02_6) sub586_02_7) sub586_02_8) sub586_02_9) sub586_02_10) sub586_02_11

end PureCerts586
