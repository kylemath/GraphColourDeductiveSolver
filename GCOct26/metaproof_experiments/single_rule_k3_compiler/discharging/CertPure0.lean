import DischargingPure
import CertD05
import CertD06
import CertD10
import CertD14

namespace DischargingPure
open DischargingExec

private theorem bool_and_left {a b : Bool} (h : (a && b) = true) : a = true := by
  cases a <;> cases b <;> cases h <;> rfl

private theorem bool_and_right {a b : Bool} (h : (a && b) = true) : b = true := by
  cases a <;> cases b <;> cases h <;> rfl

theorem certPure0_all_ok :
    (checkMirrorInv281 &&
      (checkRulesValid281 &&
        ((genCplusWordsPure 15).isEmpty &&
          (verifyShardPure 5 certHexD05 &&
            (verifyShardPure 6 certHexD06 &&
              (verifyShardPure 10 certHexD10 &&
                verifyShardPure 14 certHexD14)))))) = true := by
  native_decide

theorem mirrorPerm281_ok : checkMirrorInv281 = true :=
  bool_and_left certPure0_all_ok

theorem rules281_valid_ok : checkRulesValid281 = true :=
  bool_and_left (bool_and_right certPure0_all_ok)

theorem deg15_pure_empty : (genCplusWordsPure 15).isEmpty = true :=
  bool_and_left (bool_and_right (bool_and_right certPure0_all_ok))

theorem certPure_d05_ok : verifyShardPure 5 certHexD05 = true :=
  bool_and_left (bool_and_right (bool_and_right (bool_and_right certPure0_all_ok)))

theorem certPure_d06_ok : verifyShardPure 6 certHexD06 = true :=
  bool_and_left (bool_and_right (bool_and_right (bool_and_right (bool_and_right certPure0_all_ok))))

theorem certPure_d10_ok : verifyShardPure 10 certHexD10 = true :=
  bool_and_left (bool_and_right (bool_and_right (bool_and_right (bool_and_right (bool_and_right certPure0_all_ok)))))

theorem certPure_d14_ok : verifyShardPure 14 certHexD14 = true :=
  bool_and_right (bool_and_right (bool_and_right (bool_and_right (bool_and_right (bool_and_right certPure0_all_ok)))))

end DischargingPure
