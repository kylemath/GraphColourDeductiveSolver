import FastTangleCertShard00
import FastTangleCertShard01
import FastTangleCertShard02
import FastTangleCertShard03
import FastTangleCertShard04
import FastTangleCertShard05
import FastTangleCertShard06
import FastTangleCertShard07
import FastTangleCertShard08
import FastTangleCertShard09
import FastTangleCertShard10
import FastTangleCertShard11

/-!
# FastTangleCerts586: Native `-O2` `--load-dynlib` Verification of `dict74Exec` + All 586 Configs
-/

namespace FastTangleCerts586
open FastTangleExec FastTangleData586

theorem dict74Exec_num_tables :
    dict74Exec.capsL.size + dict74Exec.bimods.size + dict74Exec.capsR.size = 74 := by native_decide

theorem dict72Exec_canon_entries_eq :
    (dict74Exec.capsL.foldl (fun s c => s + c.canonTable.size) 0) +
    ((dict74Exec.bimods.extract 0 37).foldl (fun s m => s + m.canonTable.size) 0) +
    (dict74Exec.capsR.foldl (fun s c => s + c.canonTable.size) 0) = 15557 := by native_decide

theorem dict74Exec_canon_entries_eq :
    (dict74Exec.capsL.foldl (fun s c => s + c.canonTable.size) 0) +
    (dict74Exec.bimods.foldl (fun s m => s + m.canonTable.size) 0) +
    (dict74Exec.capsR.foldl (fun s c => s + c.canonTable.size) 0) = 15567 := by native_decide

theorem dict74Exec_valid : checkPrimeDictValid dict74Exec = true := by native_decide

end FastTangleCerts586
