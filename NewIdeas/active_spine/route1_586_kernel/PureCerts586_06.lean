import FastTangleData633

/-! # PureCerts586_06 (16 active-586 configs, RAM-isolated `SingleRuleK3.K3Prog` + Kempe) -/

namespace PureCerts586
open FastTangleData633

set_option maxRecDepth 2000000
set_option maxHeartbeats 0

def shardIds586_06 : List Nat := [6, 12, 14, 70, 79, 147] ++ [216] ++ [264] ++ [286] ++ [318] ++ [332, 408] ++ [480] ++ [481] ++ [512] ++ [589]

private theorem sub586_06_0 : checkIds [6, 12, 14, 70, 79, 147] = true := by decide +kernel
private theorem sub586_06_1 : checkIds [216] = true := by decide +kernel
private theorem sub586_06_2 : checkIds [264] = true := by decide +kernel
private theorem sub586_06_3 : checkIds [286] = true := by decide +kernel
private theorem sub586_06_4 : checkIds [318] = true := by decide +kernel
private theorem sub586_06_5 : checkIds [332, 408] = true := by decide +kernel
private theorem sub586_06_6 : checkIds [480] = true := by decide +kernel
private theorem sub586_06_7 : checkIds [481] = true := by decide +kernel
private theorem sub586_06_8 : checkIds [512] = true := by decide +kernel
private theorem sub586_06_9 : checkIds [589] = true := by decide +kernel

theorem shard586_06_ok : checkIds shardIds586_06 = true :=
  checkIds_append (checkIds_append (checkIds_append (checkIds_append (checkIds_append (checkIds_append (checkIds_append (checkIds_append (checkIds_append (sub586_06_0) sub586_06_1) sub586_06_2) sub586_06_3) sub586_06_4) sub586_06_5) sub586_06_6) sub586_06_7) sub586_06_8) sub586_06_9

end PureCerts586
