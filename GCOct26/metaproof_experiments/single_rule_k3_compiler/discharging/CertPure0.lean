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
        ((List.range 625).all (fun i => phi625Data.getD i 1 == 0) &&
          (checkKarpPure &&
            ((genCplusWordsPure 15).isEmpty &&
              ((genCplusWordsPure 16).isEmpty &&
                ((genCplusWordsPure 17).isEmpty &&
                  (verifyShardPure 5 certHexD05 &&
                    (verifyShardPure 6 certHexD06 &&
                      (verifyShardPure 10 certHexD10 &&
                        verifyShardPure 14 certHexD14)))))))))) = true := by
  native_decide

theorem mirrorPerm281_ok : checkMirrorInv281 = true :=
  bool_and_left certPure0_all_ok

theorem rules281_valid_ok : checkRulesValid281 = true :=
  bool_and_left (bool_and_right certPure0_all_ok)

theorem phi625Data_all_zero :
    (List.range 625).all (fun i => phi625Data.getD i 1 == 0) = true :=
  bool_and_left (bool_and_right (bool_and_right certPure0_all_ok))

theorem karpPure_verified : checkKarpPure = true :=
  bool_and_left (bool_and_right (bool_and_right (bool_and_right certPure0_all_ok)))

theorem deg15_pure_empty : (genCplusWordsPure 15).isEmpty = true :=
  bool_and_left (bool_and_right (bool_and_right (bool_and_right (bool_and_right certPure0_all_ok))))

theorem deg16_pure_empty : (genCplusWordsPure 16).isEmpty = true :=
  bool_and_left (bool_and_right (bool_and_right (bool_and_right (bool_and_right (bool_and_right certPure0_all_ok)))))

theorem deg17_pure_empty : (genCplusWordsPure 17).isEmpty = true :=
  bool_and_left (bool_and_right (bool_and_right (bool_and_right (bool_and_right (bool_and_right (bool_and_right certPure0_all_ok))))))

theorem certPure_d05_ok : verifyShardPure 5 certHexD05 = true :=
  bool_and_left (bool_and_right (bool_and_right (bool_and_right (bool_and_right (bool_and_right (bool_and_right (bool_and_right certPure0_all_ok)))))))

theorem certPure_d06_ok : verifyShardPure 6 certHexD06 = true :=
  bool_and_left (bool_and_right (bool_and_right (bool_and_right (bool_and_right (bool_and_right (bool_and_right (bool_and_right (bool_and_right certPure0_all_ok))))))))

theorem certPure_d10_ok : verifyShardPure 10 certHexD10 = true :=
  bool_and_left (bool_and_right (bool_and_right (bool_and_right (bool_and_right (bool_and_right (bool_and_right (bool_and_right (bool_and_right (bool_and_right certPure0_all_ok)))))))))

theorem certPure_d14_ok : verifyShardPure 14 certHexD14 = true :=
  bool_and_right (bool_and_right (bool_and_right (bool_and_right (bool_and_right (bool_and_right (bool_and_right (bool_and_right (bool_and_right (bool_and_right certPure0_all_ok)))))))))

end DischargingPure
