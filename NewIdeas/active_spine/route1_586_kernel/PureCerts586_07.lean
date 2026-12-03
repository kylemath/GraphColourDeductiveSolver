import FastTangleData633

/-! # PureCerts586_07 (16 active-586 configs, RAM-isolated `SingleRuleK3.K3Prog` + Kempe) -/

namespace PureCerts586
open FastTangleData633

set_option maxRecDepth 2000000
set_option maxHeartbeats 0

def shardIds586_07 : List Nat := [11, 13, 15, 71, 80, 148] ++ [218] ++ [287] ++ [319] ++ [333, 351, 409] ++ [443] ++ [482] ++ [483] ++ [592]

private theorem sub586_07_0 : checkIds [11, 13, 15, 71, 80, 148] = true := by decide +kernel
private theorem sub586_07_1 : checkIds [218] = true := by decide +kernel
private theorem sub586_07_2 : checkIds [287] = true := by decide +kernel
private theorem sub586_07_3 : checkIds [319] = true := by decide +kernel
private theorem sub586_07_4 : checkIds [333, 351, 409] = true := by decide +kernel
private theorem sub586_07_5 : checkIds [443] = true := by decide +kernel
private theorem sub586_07_6 : checkIds [482] = true := by decide +kernel
private theorem sub586_07_7 : checkIds [483] = true := by decide +kernel
private theorem sub586_07_8 : checkIds [592] = true := by decide +kernel

theorem shard586_07_ok : checkIds shardIds586_07 = true :=
  checkIds_append (checkIds_append (checkIds_append (checkIds_append (checkIds_append (checkIds_append (checkIds_append (checkIds_append (sub586_07_0) sub586_07_1) sub586_07_2) sub586_07_3) sub586_07_4) sub586_07_5) sub586_07_6) sub586_07_7) sub586_07_8

end PureCerts586
