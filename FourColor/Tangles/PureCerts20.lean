import FastTangleData633

/-! # PureCerts20 (20 configs, RAM-isolated `SingleRuleK3.K3Prog` + Kempe) -/

namespace PureCerts633
open FastTangleData633

set_option maxRecDepth 2000000
set_option maxHeartbeats 0

def shardIds_20 : List Nat := [45, 50] ++ [105] ++ [108, 123, 175] ++ [184] ++ [210] ++ [232] ++ [300] ++ [366, 367] ++ [376] ++ [422] ++ [459] ++ [492] ++ [528] ++ [545] ++ [575] ++ [615]

private theorem sub_20_0 : checkIds [45, 50] = true := by decide +kernel
private theorem sub_20_1 : checkIds [105] = true := by decide +kernel
private theorem sub_20_2 : checkIds [108, 123, 175] = true := by decide +kernel
private theorem sub_20_3 : checkIds [184] = true := by decide +kernel
private theorem sub_20_4 : checkIds [210] = true := by decide +kernel
private theorem sub_20_5 : checkIds [232] = true := by decide +kernel
private theorem sub_20_6 : checkIds [300] = true := by decide +kernel
private theorem sub_20_7 : checkIds [366, 367] = true := by decide +kernel
private theorem sub_20_8 : checkIds [376] = true := by decide +kernel
private theorem sub_20_9 : checkIds [422] = true := by decide +kernel
private theorem sub_20_10 : checkIds [459] = true := by decide +kernel
private theorem sub_20_11 : checkIds [492] = true := by decide +kernel
private theorem sub_20_12 : checkIds [528] = true := by decide +kernel
private theorem sub_20_13 : checkIds [545] = true := by decide +kernel
private theorem sub_20_14 : checkIds [575] = true := by decide +kernel
private theorem sub_20_15 : checkIds [615] = true := by decide +kernel

theorem shard_20_ok : checkIds shardIds_20 = true :=
  checkIds_append (checkIds_append (checkIds_append (checkIds_append (checkIds_append (checkIds_append (checkIds_append (checkIds_append (checkIds_append (checkIds_append (checkIds_append (checkIds_append (checkIds_append (checkIds_append (checkIds_append (sub_20_0) sub_20_1) sub_20_2) sub_20_3) sub_20_4) sub_20_5) sub_20_6) sub_20_7) sub_20_8) sub_20_9) sub_20_10) sub_20_11) sub_20_12) sub_20_13) sub_20_14) sub_20_15

end PureCerts633
