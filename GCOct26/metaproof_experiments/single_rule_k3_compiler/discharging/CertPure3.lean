import DischargingPure
import CertD07
import CertD08
import CertD13

namespace DischargingPure
open DischargingExec

private theorem bool_and_left {a b : Bool} (h : (a && b) = true) : a = true := by
  cases a <;> cases b <;> cases h <;> rfl

private theorem bool_and_right {a b : Bool} (h : (a && b) = true) : b = true := by
  cases a <;> cases b <;> cases h <;> rfl

theorem certPure3_all_ok :
    (verifyShardPure 7 certHexD07 &&
      (verifyShardPure 8 certHexD08 && verifyShardPure 13 certHexD13)) = true := by
  native_decide

theorem certPure_d07_ok : verifyShardPure 7 certHexD07 = true :=
  bool_and_left certPure3_all_ok
theorem certPure_d08_ok : verifyShardPure 8 certHexD08 = true :=
  bool_and_left (bool_and_right certPure3_all_ok)
theorem certPure_d13_ok : verifyShardPure 13 certHexD13 = true :=
  bool_and_right (bool_and_right certPure3_all_ok)

end DischargingPure
