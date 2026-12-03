import FastTangleData633

/-! # PureCerts586_08 (15 active-586 configs, RAM-isolated `SingleRuleK3.K3Prog` + Kempe) -/

namespace PureCerts586
open FastTangleData633

set_option maxRecDepth 2000000
set_option maxHeartbeats 0

def shardIds586_08 : List Nat := [16, 18, 24, 83, 149] ++ [220] ++ [288] ++ [320] ++ [334, 352, 410] ++ [444] ++ [484] ++ [491] ++ [629]

private theorem sub586_08_0 : checkIds [16, 18, 24, 83, 149] = true := by decide +kernel
private theorem sub586_08_1 : checkIds [220] = true := by decide +kernel
private theorem sub586_08_2 : checkIds [288] = true := by decide +kernel
private theorem sub586_08_3 : checkIds [320] = true := by decide +kernel
private theorem sub586_08_4 : checkIds [334, 352, 410] = true := by decide +kernel
private theorem sub586_08_5 : checkIds [444] = true := by decide +kernel
private theorem sub586_08_6 : checkIds [484] = true := by decide +kernel
private theorem sub586_08_7 : checkIds [491] = true := by decide +kernel
private theorem sub586_08_8 : checkIds [629] = true := by decide +kernel

theorem shard586_08_ok : checkIds shardIds586_08 = true :=
  checkIds_append (checkIds_append (checkIds_append (checkIds_append (checkIds_append (checkIds_append (checkIds_append (checkIds_append (sub586_08_0) sub586_08_1) sub586_08_2) sub586_08_3) sub586_08_4) sub586_08_5) sub586_08_6) sub586_08_7) sub586_08_8

end PureCerts586
