import FastTangleData633

/-! # PureCerts28 (20 configs, RAM-isolated `SingleRuleK3.K3Prog` + Kempe) -/

namespace PureCerts633
open FastTangleData633

set_option maxRecDepth 2000000
set_option maxHeartbeats 0

def shardIds_28 : List Nat := [58, 137] ++ [163] ++ [192] ++ [241, 246] ++ [253] ++ [269] ++ [308] ++ [325] ++ [385] ++ [386, 433] ++ [470] ++ [500] ++ [554] ++ [557] ++ [567, 591] ++ [631]

private theorem sub_28_0 : checkIds [58, 137] = true := by decide +kernel
private theorem sub_28_1 : checkIds [163] = true := by decide +kernel
private theorem sub_28_2 : checkIds [192] = true := by decide +kernel
private theorem sub_28_3 : checkIds [241, 246] = true := by decide +kernel
private theorem sub_28_4 : checkIds [253] = true := by decide +kernel
private theorem sub_28_5 : checkIds [269] = true := by decide +kernel
private theorem sub_28_6 : checkIds [308] = true := by decide +kernel
private theorem sub_28_7 : checkIds [325] = true := by decide +kernel
private theorem sub_28_8 : checkIds [385] = true := by decide +kernel
private theorem sub_28_9 : checkIds [386, 433] = true := by decide +kernel
private theorem sub_28_10 : checkIds [470] = true := by decide +kernel
private theorem sub_28_11 : checkIds [500] = true := by decide +kernel
private theorem sub_28_12 : checkIds [554] = true := by decide +kernel
private theorem sub_28_13 : checkIds [557] = true := by decide +kernel
private theorem sub_28_14 : checkIds [567, 591] = true := by decide +kernel
private theorem sub_28_15 : checkIds [631] = true := by decide +kernel

theorem shard_28_ok : checkIds shardIds_28 = true :=
  checkIds_append (checkIds_append (checkIds_append (checkIds_append (checkIds_append (checkIds_append (checkIds_append (checkIds_append (checkIds_append (checkIds_append (checkIds_append (checkIds_append (checkIds_append (checkIds_append (checkIds_append (sub_28_0) sub_28_1) sub_28_2) sub_28_3) sub_28_4) sub_28_5) sub_28_6) sub_28_7) sub_28_8) sub_28_9) sub_28_10) sub_28_11) sub_28_12) sub_28_13) sub_28_14) sub_28_15

end PureCerts633
