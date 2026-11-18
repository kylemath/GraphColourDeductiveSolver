import K3SynthExec

/-!
# K3SynthDict74: Native `--load-dynlib` Verification that All `72 / 72` Base Prime Tangle Tables
  (and All `74 / 74` `dict74Exec` Tables) Synthesize Bit-for-Bit Identically (`0` Mismatches)
  from `SingleRuleK3.K3Prog.seedK3`!
-/

namespace K3SynthDict74
open SingleRuleK3 FastTangleExec FastTangleData586 K3SynthExec

theorem capsL_6_synthesized_from_seedK3 : checkCapsLSynth = true := by native_decide

theorem bimods_37_synthesized_from_seedK3 : checkBimods37Synth = true := by native_decide

theorem capsR_29_synthesized_from_seedK3 : checkCapsRSynth = true := by native_decide

/-- **All `72 / 72` Base Prime Tangle Tables (`6 L + 37 M + 29 R`, `15,557` canonical entries)**
in `dict74Exec` are synthesized identically (`0` mismatches) from `SingleRuleK3.K3Prog.seedK3`! -/
theorem dict72Exec_all72_synthesized_from_seedK3 :
    checkAll72FromSeedK3 = true := by native_decide

/-- **All `74 / 74` Prime Tangle Tables (`6 L + 39 M + 29 R`, `15,567` canonical entries)**
in `dict74Exec` are synthesized identically (`0` mismatches) from `SingleRuleK3.K3Prog.seedK3`! -/
theorem dict74Exec_all74_synthesized_from_seedK3 :
    checkAll74FromSeedK3 = true := by native_decide

end K3SynthDict74

#print axioms K3SynthExec.evalK3ProgCanonFast_iff_validColoring
#print axioms K3SynthDict74.dict72Exec_all72_synthesized_from_seedK3
#print axioms K3SynthDict74.dict74Exec_all74_synthesized_from_seedK3
