import FastTangleData633

/-! # PureCerts26 (20 configs, RAM-isolated `SingleRuleK3.K3Prog` + Kempe) -/

namespace PureCerts633
open FastTangleData633

set_option maxRecDepth 2000000
set_option maxHeartbeats 0

def shardIds_26 : List Nat := [56, 116, 132, 135] ++ [161] ++ [190] ++ [239] ++ [244] ++ [251] ++ [306] ++ [375] ++ [383] ++ [424, 431] ++ [468] ++ [498] ++ [544] ++ [552] ++ [581] ++ [628]

private theorem sub_26_0 : checkIds [56, 116, 132, 135] = true := by decide +kernel
private theorem sub_26_1 : checkIds [161] = true := by decide +kernel
private theorem sub_26_2 : checkIds [190] = true := by decide +kernel
private theorem sub_26_3 : checkIds [239] = true := by decide +kernel
private theorem sub_26_4 : checkIds [244] = true := by decide +kernel
private theorem sub_26_5 : checkIds [251] = true := by decide +kernel
private theorem sub_26_6 : checkIds [306] = true := by decide +kernel
private theorem sub_26_7 : checkIds [375] = true := by decide +kernel
private theorem sub_26_8 : checkIds [383] = true := by decide +kernel
private theorem sub_26_9 : checkIds [424, 431] = true := by decide +kernel
private theorem sub_26_10 : checkIds [468] = true := by decide +kernel
private theorem sub_26_11 : checkIds [498] = true := by decide +kernel
private theorem sub_26_12 : checkIds [544] = true := by decide +kernel
private theorem sub_26_13 : checkIds [552] = true := by decide +kernel
private theorem sub_26_14 : checkIds [581] = true := by decide +kernel
private theorem sub_26_15 : checkIds [628] = true := by decide +kernel

theorem shard_26_ok : checkIds shardIds_26 = true :=
  checkIds_append (checkIds_append (checkIds_append (checkIds_append (checkIds_append (checkIds_append (checkIds_append (checkIds_append (checkIds_append (checkIds_append (checkIds_append (checkIds_append (checkIds_append (checkIds_append (checkIds_append (sub_26_0) sub_26_1) sub_26_2) sub_26_3) sub_26_4) sub_26_5) sub_26_6) sub_26_7) sub_26_8) sub_26_9) sub_26_10) sub_26_11) sub_26_12) sub_26_13) sub_26_14) sub_26_15

end PureCerts633
