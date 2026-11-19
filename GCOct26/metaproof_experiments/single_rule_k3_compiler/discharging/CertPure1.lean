import DischargingPure
import CertD09
import CertD11

namespace DischargingPure
open DischargingExec

private theorem bool_and_left {a b : Bool} (h : (a && b) = true) : a = true := by
  cases a <;> cases b <;> cases h <;> rfl

private theorem bool_and_right {a b : Bool} (h : (a && b) = true) : b = true := by
  cases a <;> cases b <;> cases h <;> rfl

theorem certPure1_all_ok :
    (verifyShardPure 9 certHexD09 && verifyShardPure 11 certHexD11) = true := by
  native_decide

theorem certPure_d09_ok : verifyShardPure 9 certHexD09 = true :=
  bool_and_left certPure1_all_ok
theorem certPure_d11_ok : verifyShardPure 11 certHexD11 = true :=
  bool_and_right certPure1_all_ok

end DischargingPure
