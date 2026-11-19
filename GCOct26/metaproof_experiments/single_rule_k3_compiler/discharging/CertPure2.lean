import DischargingPure
import CertD11
import CertD12

namespace DischargingPure
open DischargingExec

private theorem bool_and_left {a b : Bool} (h : (a && b) = true) : a = true := by
  cases a <;> cases b <;> cases h <;> rfl

private theorem bool_and_right {a b : Bool} (h : (a && b) = true) : b = true := by
  cases a <;> cases b <;> cases h <;> rfl

theorem certPure2_all_ok :
    (verifyShardPure 11 certHexD11 && verifyShardPure 12 certHexD12) = true := by
  native_decide

theorem certPure_d11_ok : verifyShardPure 11 certHexD11 = true :=
  bool_and_left certPure2_all_ok
theorem certPure_d12_ok : verifyShardPure 12 certHexD12 = true :=
  bool_and_right certPure2_all_ok

end DischargingPure
