import FastTangleData633

/-! # PureCerts27 (20 configs, RAM-isolated `SingleRuleK3.K3Prog` + Kempe) -/

namespace PureCerts633
open FastTangleData633

set_option maxRecDepth 2000000
set_option maxHeartbeats 0

def shardIds_27 : List Nat := [57, 136] ++ [162] ++ [191] ++ [201] ++ [240] ++ [245] ++ [252] ++ [307] ++ [324, 382] ++ [384] ++ [426, 432] ++ [469] ++ [499] ++ [550] ++ [553] ++ [590] ++ [630]

private theorem sub_27_0 : checkIds [57, 136] = true := by decide +kernel
private theorem sub_27_1 : checkIds [162] = true := by decide +kernel
private theorem sub_27_2 : checkIds [191] = true := by decide +kernel
private theorem sub_27_3 : checkIds [201] = true := by decide +kernel
private theorem sub_27_4 : checkIds [240] = true := by decide +kernel
private theorem sub_27_5 : checkIds [245] = true := by decide +kernel
private theorem sub_27_6 : checkIds [252] = true := by decide +kernel
private theorem sub_27_7 : checkIds [307] = true := by decide +kernel
private theorem sub_27_8 : checkIds [324, 382] = true := by decide +kernel
private theorem sub_27_9 : checkIds [384] = true := by decide +kernel
private theorem sub_27_10 : checkIds [426, 432] = true := by decide +kernel
private theorem sub_27_11 : checkIds [469] = true := by decide +kernel
private theorem sub_27_12 : checkIds [499] = true := by decide +kernel
private theorem sub_27_13 : checkIds [550] = true := by decide +kernel
private theorem sub_27_14 : checkIds [553] = true := by decide +kernel
private theorem sub_27_15 : checkIds [590] = true := by decide +kernel
private theorem sub_27_16 : checkIds [630] = true := by decide +kernel

theorem shard_27_ok : checkIds shardIds_27 = true :=
  checkIds_append (checkIds_append (checkIds_append (checkIds_append (checkIds_append (checkIds_append (checkIds_append (checkIds_append (checkIds_append (checkIds_append (checkIds_append (checkIds_append (checkIds_append (checkIds_append (checkIds_append (checkIds_append (sub_27_0) sub_27_1) sub_27_2) sub_27_3) sub_27_4) sub_27_5) sub_27_6) sub_27_7) sub_27_8) sub_27_9) sub_27_10) sub_27_11) sub_27_12) sub_27_13) sub_27_14) sub_27_15) sub_27_16

end PureCerts633
