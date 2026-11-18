import DischargingPure
import CertD05
import CertD06
import CertD10

namespace DischargingPure
open DischargingExec

theorem mirrorPerm281_ok : checkMirrorInv281 = true := by native_decide
theorem rules281_valid_ok : checkRulesValid281 = true := by native_decide
theorem phi625Data_all_zero :
    (List.range 625).all (fun i => phi625Data.getD i 1 == 0) = true := by native_decide
theorem karpPure_verified : checkKarpPure = true := by native_decide
theorem deg16_pure_empty : (genCplusWordsPure 16).isEmpty = true := by native_decide
theorem deg17_pure_empty : (genCplusWordsPure 17).isEmpty = true := by native_decide

theorem certPure_d05_ok : verifyShardPure 5 certHexD05 = true := by native_decide
theorem certPure_d06_ok : verifyShardPure 6 certHexD06 = true := by native_decide
theorem certPure_d10_ok : verifyShardPure 10 certHexD10 = true := by native_decide

end DischargingPure
