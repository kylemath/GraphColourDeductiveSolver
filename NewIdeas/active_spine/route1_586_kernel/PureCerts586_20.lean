import FastTangleData633

/-! # PureCerts586_20 (17 active-586 configs, RAM-isolated `SingleRuleK3.K3Prog` + Kempe) -/

namespace PureCerts586
open FastTangleData633

set_option maxRecDepth 2000000
set_option maxHeartbeats 0

def shardIds586_20 : List Nat := [45, 50] ++ [105] ++ [108, 123, 175] ++ [184] ++ [232] ++ [300] ++ [367] ++ [376] ++ [422] ++ [459] ++ [492] ++ [528] ++ [575] ++ [615]

private theorem sub586_20_0 : checkIds [45, 50] = true := by decide +kernel
private theorem sub586_20_1 : checkIds [105] = true := by decide +kernel
private theorem sub586_20_2 : checkIds [108, 123, 175] = true := by decide +kernel
private theorem sub586_20_3 : checkIds [184] = true := by decide +kernel
private theorem sub586_20_4 : checkIds [232] = true := by decide +kernel
private theorem sub586_20_5 : checkIds [300] = true := by decide +kernel
private theorem sub586_20_6 : checkIds [367] = true := by decide +kernel
private theorem sub586_20_7 : checkIds [376] = true := by decide +kernel
private theorem sub586_20_8 : checkIds [422] = true := by decide +kernel
private theorem sub586_20_9 : checkIds [459] = true := by decide +kernel
private theorem sub586_20_10 : checkIds [492] = true := by decide +kernel
private theorem sub586_20_11 : checkIds [528] = true := by decide +kernel
private theorem sub586_20_12 : checkIds [575] = true := by decide +kernel
private theorem sub586_20_13 : checkIds [615] = true := by decide +kernel

theorem shard586_20_ok : checkIds shardIds586_20 = true :=
  checkIds_append (checkIds_append (checkIds_append (checkIds_append (checkIds_append (checkIds_append (checkIds_append (checkIds_append (checkIds_append (checkIds_append (checkIds_append (checkIds_append (checkIds_append (sub586_20_0) sub586_20_1) sub586_20_2) sub586_20_3) sub586_20_4) sub586_20_5) sub586_20_6) sub586_20_7) sub586_20_8) sub586_20_9) sub586_20_10) sub586_20_11) sub586_20_12) sub586_20_13

end PureCerts586
