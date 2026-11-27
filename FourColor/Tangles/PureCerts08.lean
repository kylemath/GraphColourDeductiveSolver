import FastTangleData633

/-! # PureCerts08 (19 configs, RAM-isolated `SingleRuleK3.K3Prog` + Kempe) -/

namespace PureCerts633
open FastTangleData633

set_option maxRecDepth 2000000
set_option maxHeartbeats 0

def shardIds_08 : List Nat := [16, 18, 24, 77, 83, 149] ++ [220] ++ [266] ++ [288] ++ [320] ++ [334, 352, 410] ++ [444] ++ [484] ++ [491] ++ [516] ++ [593] ++ [629]

private theorem sub_08_0 : checkIds [16, 18, 24, 77, 83, 149] = true := by decide +kernel
private theorem sub_08_1 : checkIds [220] = true := by decide +kernel
private theorem sub_08_2 : checkIds [266] = true := by decide +kernel
private theorem sub_08_3 : checkIds [288] = true := by decide +kernel
private theorem sub_08_4 : checkIds [320] = true := by decide +kernel
private theorem sub_08_5 : checkIds [334, 352, 410] = true := by decide +kernel
private theorem sub_08_6 : checkIds [444] = true := by decide +kernel
private theorem sub_08_7 : checkIds [484] = true := by decide +kernel
private theorem sub_08_8 : checkIds [491] = true := by decide +kernel
private theorem sub_08_9 : checkIds [516] = true := by decide +kernel
private theorem sub_08_10 : checkIds [593] = true := by decide +kernel
private theorem sub_08_11 : checkIds [629] = true := by decide +kernel

theorem shard_08_ok : checkIds shardIds_08 = true :=
  checkIds_append (checkIds_append (checkIds_append (checkIds_append (checkIds_append (checkIds_append (checkIds_append (checkIds_append (checkIds_append (checkIds_append (checkIds_append (sub_08_0) sub_08_1) sub_08_2) sub_08_3) sub_08_4) sub_08_5) sub_08_6) sub_08_7) sub_08_8) sub_08_9) sub_08_10) sub_08_11

end PureCerts633
