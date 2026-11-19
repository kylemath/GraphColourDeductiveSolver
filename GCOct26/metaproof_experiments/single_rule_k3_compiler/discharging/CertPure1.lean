import DischargingPure
import CertD09
import CertD14
import CertD15

namespace DischargingPure
open DischargingExec

private theorem bool_and_left {a b : Bool} (h : (a && b) = true) : a = true := by
  cases a <;> cases b <;> cases h <;> rfl

private theorem bool_and_right {a b : Bool} (h : (a && b) = true) : b = true := by
  cases a <;> cases b <;> cases h <;> rfl

theorem certPure1_all_ok :
    (verifyShardPure 9 certHexD09 &&
      (verifyShardPure 14 certHexD14 && verifyShardPure 15 certHexD15)) = true := by
  native_decide

theorem certPure_d09_ok : verifyShardPure 9 certHexD09 = true :=
  bool_and_left certPure1_all_ok
theorem certPure_d14_ok : verifyShardPure 14 certHexD14 = true :=
  bool_and_left (bool_and_right certPure1_all_ok)
theorem certPure_d15_ok : verifyShardPure 15 certHexD15 = true :=
  bool_and_right (bool_and_right certPure1_all_ok)

end DischargingPure
