import FastTangleData633

/-! # PureCerts21 (20 configs, RAM-isolated `SingleRuleK3.K3Prog` + Kempe) -/

namespace PureCerts633
open FastTangleData633

set_option maxRecDepth 2000000
set_option maxHeartbeats 0

def shardIds_21 : List Nat := [47, 51] ++ [106] ++ [124, 126, 176] ++ [185] ++ [211] ++ [233] ++ [301] ++ [368] ++ [377] ++ [401, 425] ++ [460] ++ [493] ++ [529] ++ [546] ++ [576] ++ [616]

private theorem sub_21_0 : checkIds [47, 51] = true := by decide +kernel
private theorem sub_21_1 : checkIds [106] = true := by decide +kernel
private theorem sub_21_2 : checkIds [124, 126, 176] = true := by decide +kernel
private theorem sub_21_3 : checkIds [185] = true := by decide +kernel
private theorem sub_21_4 : checkIds [211] = true := by decide +kernel
private theorem sub_21_5 : checkIds [233] = true := by decide +kernel
private theorem sub_21_6 : checkIds [301] = true := by decide +kernel
private theorem sub_21_7 : checkIds [368] = true := by decide +kernel
private theorem sub_21_8 : checkIds [377] = true := by decide +kernel
private theorem sub_21_9 : checkIds [401, 425] = true := by decide +kernel
private theorem sub_21_10 : checkIds [460] = true := by decide +kernel
private theorem sub_21_11 : checkIds [493] = true := by decide +kernel
private theorem sub_21_12 : checkIds [529] = true := by decide +kernel
private theorem sub_21_13 : checkIds [546] = true := by decide +kernel
private theorem sub_21_14 : checkIds [576] = true := by decide +kernel
private theorem sub_21_15 : checkIds [616] = true := by decide +kernel

theorem shard_21_ok : checkIds shardIds_21 = true :=
  checkIds_append (checkIds_append (checkIds_append (checkIds_append (checkIds_append (checkIds_append (checkIds_append (checkIds_append (checkIds_append (checkIds_append (checkIds_append (checkIds_append (checkIds_append (checkIds_append (checkIds_append (sub_21_0) sub_21_1) sub_21_2) sub_21_3) sub_21_4) sub_21_5) sub_21_6) sub_21_7) sub_21_8) sub_21_9) sub_21_10) sub_21_11) sub_21_12) sub_21_13) sub_21_14) sub_21_15

end PureCerts633
