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
# FastTangleCerts586: Re-exports All 12 Parallel Consolidated Configuration Shards (586 Configurations)
Prime dictionary validity (`dict74Exec_valid_from_seedK3`) is proved deductively from `seedK3`
in `K3SynthDict74.lean`.
-/

namespace FastTangleCerts586
open FastTangleExec FastTangleData586

theorem dict74Exec_num_tables_and_entries :
    [dict74Exec.capsL.size + dict74Exec.bimods.size + dict74Exec.capsR.size,
     (dict74Exec.capsL.foldl (fun s c => s + c.canonTable.size) 0) +
       ((dict74Exec.bimods.extract 0 37).foldl (fun s m => s + m.canonTable.size) 0) +
       (dict74Exec.capsR.foldl (fun s c => s + c.canonTable.size) 0),
     (dict74Exec.capsL.foldl (fun s c => s + c.canonTable.size) 0) +
       (dict74Exec.bimods.foldl (fun s m => s + m.canonTable.size) 0) +
       (dict74Exec.capsR.foldl (fun s c => s + c.canonTable.size) 0)] =
    [74, 15557, 15567] := by
  native_decide

theorem dict74Exec_num_tables :
    dict74Exec.capsL.size + dict74Exec.bimods.size + dict74Exec.capsR.size = 74 :=
  congrArg (fun l => l.getD 0 0) dict74Exec_num_tables_and_entries

theorem dict72Exec_canon_entries_eq :
    (dict74Exec.capsL.foldl (fun s c => s + c.canonTable.size) 0) +
    ((dict74Exec.bimods.extract 0 37).foldl (fun s m => s + m.canonTable.size) 0) +
    (dict74Exec.capsR.foldl (fun s c => s + c.canonTable.size) 0) = 15557 :=
  congrArg (fun l => l.getD 1 0) dict74Exec_num_tables_and_entries

theorem dict74Exec_canon_entries_eq :
    (dict74Exec.capsL.foldl (fun s c => s + c.canonTable.size) 0) +
    (dict74Exec.bimods.foldl (fun s m => s + m.canonTable.size) 0) +
    (dict74Exec.capsR.foldl (fun s c => s + c.canonTable.size) 0) = 15567 :=
  congrArg (fun l => l.getD 2 0) dict74Exec_num_tables_and_entries

end FastTangleCerts586