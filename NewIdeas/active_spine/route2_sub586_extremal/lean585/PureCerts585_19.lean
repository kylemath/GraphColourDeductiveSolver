import FastTangleData633

/-! # PureCerts585_19 (20 active-585 configs, `cid = 299` removed, RAM-isolated `SingleRuleK3.K3Prog` + Kempe) -/

namespace PureCerts585
open FastTangleData633

set_option maxRecDepth 2000000
set_option maxHeartbeats 0

def shardIds585_19 : List Nat := [0, 44, 49, 99] ++ [103] ++ [122, 174] ++ [183] ++ [209] ++ [231] ++ [362, 365] ++ [373] ++ [421] ++ [458] ++ [489] ++ [526] ++ [543] ++ [574] ++ [611]

private theorem sub585_19_0 : checkIds [0, 44, 49, 99] = true := by decide +kernel
private theorem sub585_19_1 : checkIds [103] = true := by decide +kernel
private theorem sub585_19_2 : checkIds [122, 174] = true := by decide +kernel
private theorem sub585_19_3 : checkIds [183] = true := by decide +kernel
private theorem sub585_19_4 : checkIds [209] = true := by decide +kernel
private theorem sub585_19_5 : checkIds [231] = true := by decide +kernel
private theorem sub585_19_6 : checkIds [362, 365] = true := by decide +kernel
private theorem sub585_19_7 : checkIds [373] = true := by decide +kernel
private theorem sub585_19_8 : checkIds [421] = true := by decide +kernel
private theorem sub585_19_9 : checkIds [458] = true := by decide +kernel
private theorem sub585_19_10 : checkIds [489] = true := by decide +kernel
private theorem sub585_19_11 : checkIds [526] = true := by decide +kernel
private theorem sub585_19_12 : checkIds [543] = true := by decide +kernel
private theorem sub585_19_13 : checkIds [574] = true := by decide +kernel
private theorem sub585_19_14 : checkIds [611] = true := by decide +kernel

theorem shard585_19_ok : checkIds shardIds585_19 = true :=
  checkIds_append (checkIds_append (checkIds_append (checkIds_append (checkIds_append (checkIds_append (checkIds_append (checkIds_append (checkIds_append (checkIds_append (checkIds_append (checkIds_append (checkIds_append (checkIds_append (sub585_19_0) sub585_19_1) sub585_19_2) sub585_19_3) sub585_19_4) sub585_19_5) sub585_19_6) sub585_19_7) sub585_19_8) sub585_19_9) sub585_19_10) sub585_19_11) sub585_19_12) sub585_19_13) sub585_19_14

end PureCerts585
