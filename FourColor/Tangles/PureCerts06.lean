import FastTangleData633

/-! # PureCerts06 (19 configs, RAM-isolated `SingleRuleK3.K3Prog` + Kempe) -/

namespace PureCerts633
open FastTangleData633

set_option maxRecDepth 2000000
set_option maxHeartbeats 0

def shardIds_06 : List Nat := [6, 12, 14, 70, 79, 147] ++ [216] ++ [264] ++ [286] ++ [318] ++ [332, 350, 408] ++ [440] ++ [480] ++ [481] ++ [512] ++ [589] ++ [619]

private theorem sub_06_0 : checkIds [6, 12, 14, 70, 79, 147] = true := by decide +kernel
private theorem sub_06_1 : checkIds [216] = true := by decide +kernel
private theorem sub_06_2 : checkIds [264] = true := by decide +kernel
private theorem sub_06_3 : checkIds [286] = true := by decide +kernel
private theorem sub_06_4 : checkIds [318] = true := by decide +kernel
private theorem sub_06_5 : checkIds [332, 350, 408] = true := by decide +kernel
private theorem sub_06_6 : checkIds [440] = true := by decide +kernel
private theorem sub_06_7 : checkIds [480] = true := by decide +kernel
private theorem sub_06_8 : checkIds [481] = true := by decide +kernel
private theorem sub_06_9 : checkIds [512] = true := by decide +kernel
private theorem sub_06_10 : checkIds [589] = true := by decide +kernel
private theorem sub_06_11 : checkIds [619] = true := by decide +kernel

theorem shard_06_ok : checkIds shardIds_06 = true :=
  checkIds_append (checkIds_append (checkIds_append (checkIds_append (checkIds_append (checkIds_append (checkIds_append (checkIds_append (checkIds_append (checkIds_append (checkIds_append (sub_06_0) sub_06_1) sub_06_2) sub_06_3) sub_06_4) sub_06_5) sub_06_6) sub_06_7) sub_06_8) sub_06_9) sub_06_10) sub_06_11

end PureCerts633
