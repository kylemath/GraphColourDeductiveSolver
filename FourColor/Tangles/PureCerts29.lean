import FastTangleData633

/-! # PureCerts29 (22 configs, RAM-isolated `SingleRuleK3.K3Prog` + Kempe) -/

namespace PureCerts633
open FastTangleData633

set_option maxRecDepth 2000000
set_option maxHeartbeats 0

def shardIds_29 : List Nat := [19, 59, 62, 65, 138] ++ [164] ++ [193] ++ [247] ++ [254] ++ [276] ++ [309] ++ [326, 329, 387] ++ [394] ++ [434] ++ [471] ++ [501] ++ [558] ++ [561] ++ [568, 597]

private theorem sub_29_0 : checkIds [19, 59, 62, 65, 138] = true := by decide +kernel
private theorem sub_29_1 : checkIds [164] = true := by decide +kernel
private theorem sub_29_2 : checkIds [193] = true := by decide +kernel
private theorem sub_29_3 : checkIds [247] = true := by decide +kernel
private theorem sub_29_4 : checkIds [254] = true := by decide +kernel
private theorem sub_29_5 : checkIds [276] = true := by decide +kernel
private theorem sub_29_6 : checkIds [309] = true := by decide +kernel
private theorem sub_29_7 : checkIds [326, 329, 387] = true := by decide +kernel
private theorem sub_29_8 : checkIds [394] = true := by decide +kernel
private theorem sub_29_9 : checkIds [434] = true := by decide +kernel
private theorem sub_29_10 : checkIds [471] = true := by decide +kernel
private theorem sub_29_11 : checkIds [501] = true := by decide +kernel
private theorem sub_29_12 : checkIds [558] = true := by decide +kernel
private theorem sub_29_13 : checkIds [561] = true := by decide +kernel
private theorem sub_29_14 : checkIds [568, 597] = true := by decide +kernel

theorem shard_29_ok : checkIds shardIds_29 = true :=
  checkIds_append (checkIds_append (checkIds_append (checkIds_append (checkIds_append (checkIds_append (checkIds_append (checkIds_append (checkIds_append (checkIds_append (checkIds_append (checkIds_append (checkIds_append (checkIds_append (sub_29_0) sub_29_1) sub_29_2) sub_29_3) sub_29_4) sub_29_5) sub_29_6) sub_29_7) sub_29_8) sub_29_9) sub_29_10) sub_29_11) sub_29_12) sub_29_13) sub_29_14

end PureCerts633
