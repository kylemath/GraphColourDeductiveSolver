import FastTangleData633

/-! # PureCerts11 (21 configs, RAM-isolated `SingleRuleK3.K3Prog` + Kempe) -/

namespace PureCerts633
open FastTangleData633

set_option maxRecDepth 2000000
set_option maxHeartbeats 0

def shardIds_11 : List Nat := [29, 37, 38] ++ [86] ++ [88, 113, 153] ++ [169] ++ [198] ++ [223] ++ [270] ++ [291] ++ [337, 356] ++ [393] ++ [413] ++ [447] ++ [514] ++ [522] ++ [531] ++ [600]

private theorem sub_11_0 : checkIds [29, 37, 38] = true := by decide +kernel
private theorem sub_11_1 : checkIds [86] = true := by decide +kernel
private theorem sub_11_2 : checkIds [88, 113, 153] = true := by decide +kernel
private theorem sub_11_3 : checkIds [169] = true := by decide +kernel
private theorem sub_11_4 : checkIds [198] = true := by decide +kernel
private theorem sub_11_5 : checkIds [223] = true := by decide +kernel
private theorem sub_11_6 : checkIds [270] = true := by decide +kernel
private theorem sub_11_7 : checkIds [291] = true := by decide +kernel
private theorem sub_11_8 : checkIds [337, 356] = true := by decide +kernel
private theorem sub_11_9 : checkIds [393] = true := by decide +kernel
private theorem sub_11_10 : checkIds [413] = true := by decide +kernel
private theorem sub_11_11 : checkIds [447] = true := by decide +kernel
private theorem sub_11_12 : checkIds [514] = true := by decide +kernel
private theorem sub_11_13 : checkIds [522] = true := by decide +kernel
private theorem sub_11_14 : checkIds [531] = true := by decide +kernel
private theorem sub_11_15 : checkIds [600] = true := by decide +kernel

theorem shard_11_ok : checkIds shardIds_11 = true :=
  checkIds_append (checkIds_append (checkIds_append (checkIds_append (checkIds_append (checkIds_append (checkIds_append (checkIds_append (checkIds_append (checkIds_append (checkIds_append (checkIds_append (checkIds_append (checkIds_append (checkIds_append (sub_11_0) sub_11_1) sub_11_2) sub_11_3) sub_11_4) sub_11_5) sub_11_6) sub_11_7) sub_11_8) sub_11_9) sub_11_10) sub_11_11) sub_11_12) sub_11_13) sub_11_14) sub_11_15

end PureCerts633
