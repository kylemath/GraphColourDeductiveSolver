import FastTangleData633

/-! # PureCerts586_28 (20 active-586 configs, RAM-isolated `SingleRuleK3.K3Prog` + Kempe) -/

namespace PureCerts586
open FastTangleData633

set_option maxRecDepth 2000000
set_option maxHeartbeats 0

def shardIds586_28 : List Nat := [58, 137] ++ [163] ++ [192] ++ [241, 246] ++ [253] ++ [269] ++ [308] ++ [325] ++ [385] ++ [386, 433] ++ [470] ++ [500] ++ [554] ++ [557] ++ [567, 591] ++ [631]

private theorem sub586_28_0 : checkIds [58, 137] = true := by decide +kernel
private theorem sub586_28_1 : checkIds [163] = true := by decide +kernel
private theorem sub586_28_2 : checkIds [192] = true := by decide +kernel
private theorem sub586_28_3 : checkIds [241, 246] = true := by decide +kernel
private theorem sub586_28_4 : checkIds [253] = true := by decide +kernel
private theorem sub586_28_5 : checkIds [269] = true := by decide +kernel
private theorem sub586_28_6 : checkIds [308] = true := by decide +kernel
private theorem sub586_28_7 : checkIds [325] = true := by decide +kernel
private theorem sub586_28_8 : checkIds [385] = true := by decide +kernel
private theorem sub586_28_9 : checkIds [386, 433] = true := by decide +kernel
private theorem sub586_28_10 : checkIds [470] = true := by decide +kernel
private theorem sub586_28_11 : checkIds [500] = true := by decide +kernel
private theorem sub586_28_12 : checkIds [554] = true := by decide +kernel
private theorem sub586_28_13 : checkIds [557] = true := by decide +kernel
private theorem sub586_28_14 : checkIds [567, 591] = true := by decide +kernel
private theorem sub586_28_15 : checkIds [631] = true := by decide +kernel

theorem shard586_28_ok : checkIds shardIds586_28 = true :=
  checkIds_append (checkIds_append (checkIds_append (checkIds_append (checkIds_append (checkIds_append (checkIds_append (checkIds_append (checkIds_append (checkIds_append (checkIds_append (checkIds_append (checkIds_append (checkIds_append (checkIds_append (sub586_28_0) sub586_28_1) sub586_28_2) sub586_28_3) sub586_28_4) sub586_28_5) sub586_28_6) sub586_28_7) sub586_28_8) sub586_28_9) sub586_28_10) sub586_28_11) sub586_28_12) sub586_28_13) sub586_28_14) sub586_28_15

end PureCerts586
