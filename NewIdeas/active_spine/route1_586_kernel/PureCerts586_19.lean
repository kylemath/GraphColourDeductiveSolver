import FastTangleData633

/-! # PureCerts586_19 (21 active-586 configs, RAM-isolated `SingleRuleK3.K3Prog` + Kempe) -/

namespace PureCerts586
open FastTangleData633

set_option maxRecDepth 2000000
set_option maxHeartbeats 0

def shardIds586_19 : List Nat := [0, 44, 49, 99] ++ [103] ++ [122, 174] ++ [183] ++ [209] ++ [231] ++ [299] ++ [362, 365] ++ [373] ++ [421] ++ [458] ++ [489] ++ [526] ++ [543] ++ [574] ++ [611]

private theorem sub586_19_0 : checkIds [0, 44, 49, 99] = true := by decide +kernel
private theorem sub586_19_1 : checkIds [103] = true := by decide +kernel
private theorem sub586_19_2 : checkIds [122, 174] = true := by decide +kernel
private theorem sub586_19_3 : checkIds [183] = true := by decide +kernel
private theorem sub586_19_4 : checkIds [209] = true := by decide +kernel
private theorem sub586_19_5 : checkIds [231] = true := by decide +kernel
private theorem sub586_19_6 : checkIds [299] = true := by decide +kernel
private theorem sub586_19_7 : checkIds [362, 365] = true := by decide +kernel
private theorem sub586_19_8 : checkIds [373] = true := by decide +kernel
private theorem sub586_19_9 : checkIds [421] = true := by decide +kernel
private theorem sub586_19_10 : checkIds [458] = true := by decide +kernel
private theorem sub586_19_11 : checkIds [489] = true := by decide +kernel
private theorem sub586_19_12 : checkIds [526] = true := by decide +kernel
private theorem sub586_19_13 : checkIds [543] = true := by decide +kernel
private theorem sub586_19_14 : checkIds [574] = true := by decide +kernel
private theorem sub586_19_15 : checkIds [611] = true := by decide +kernel

theorem shard586_19_ok : checkIds shardIds586_19 = true :=
  checkIds_append (checkIds_append (checkIds_append (checkIds_append (checkIds_append (checkIds_append (checkIds_append (checkIds_append (checkIds_append (checkIds_append (checkIds_append (checkIds_append (checkIds_append (checkIds_append (checkIds_append (sub586_19_0) sub586_19_1) sub586_19_2) sub586_19_3) sub586_19_4) sub586_19_5) sub586_19_6) sub586_19_7) sub586_19_8) sub586_19_9) sub586_19_10) sub586_19_11) sub586_19_12) sub586_19_13) sub586_19_14) sub586_19_15

end PureCerts586
