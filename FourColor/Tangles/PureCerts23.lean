import FastTangleData633

/-! # PureCerts23 (20 configs, RAM-isolated `SingleRuleK3.K3Prog` + Kempe) -/

namespace PureCerts633
open FastTangleData633

set_option maxRecDepth 2000000
set_option maxHeartbeats 0

def shardIds_23 : List Nat := [53, 110, 128, 129] ++ [151] ++ [187] ++ [217] ++ [235] ++ [236] ++ [303] ++ [370] ++ [379] ++ [403, 428] ++ [465] ++ [495] ++ [537] ++ [548] ++ [578] ++ [625]

private theorem sub_23_0 : checkIds [53, 110, 128, 129] = true := by decide +kernel
private theorem sub_23_1 : checkIds [151] = true := by decide +kernel
private theorem sub_23_2 : checkIds [187] = true := by decide +kernel
private theorem sub_23_3 : checkIds [217] = true := by decide +kernel
private theorem sub_23_4 : checkIds [235] = true := by decide +kernel
private theorem sub_23_5 : checkIds [236] = true := by decide +kernel
private theorem sub_23_6 : checkIds [303] = true := by decide +kernel
private theorem sub_23_7 : checkIds [370] = true := by decide +kernel
private theorem sub_23_8 : checkIds [379] = true := by decide +kernel
private theorem sub_23_9 : checkIds [403, 428] = true := by decide +kernel
private theorem sub_23_10 : checkIds [465] = true := by decide +kernel
private theorem sub_23_11 : checkIds [495] = true := by decide +kernel
private theorem sub_23_12 : checkIds [537] = true := by decide +kernel
private theorem sub_23_13 : checkIds [548] = true := by decide +kernel
private theorem sub_23_14 : checkIds [578] = true := by decide +kernel
private theorem sub_23_15 : checkIds [625] = true := by decide +kernel

theorem shard_23_ok : checkIds shardIds_23 = true :=
  checkIds_append (checkIds_append (checkIds_append (checkIds_append (checkIds_append (checkIds_append (checkIds_append (checkIds_append (checkIds_append (checkIds_append (checkIds_append (checkIds_append (checkIds_append (checkIds_append (checkIds_append (sub_23_0) sub_23_1) sub_23_2) sub_23_3) sub_23_4) sub_23_5) sub_23_6) sub_23_7) sub_23_8) sub_23_9) sub_23_10) sub_23_11) sub_23_12) sub_23_13) sub_23_14) sub_23_15

end PureCerts633
