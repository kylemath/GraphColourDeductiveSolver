import PureTangleKempe
import FastTangleData633

/-!
# PureCerts25 (Tier B, 12 configs, 185 total Kempe rounds, zero-snapshot)
-/

namespace PureCerts633
open PureTangleKempe FastTangleData633

set_option maxRecDepth 2000000
set_option maxHeartbeats 0

theorem cert_159 : checkPureLinearCFCert dict79Exec word_159 ms_159 cf_159 eqR_159 eqI_159 lbl_159 = true := by
  decide +kernel

theorem cert_207 : checkPureLinearDCert dict79Exec word_207 cf_207 = true := by
  decide +kernel

theorem cert_396 : checkPureLinearCFCert dict79Exec word_396 ms_396 cf_396 eqR_396 eqI_396 lbl_396 = true := by
  decide +kernel

theorem cert_438 : checkPureLinearDCert dict79Exec word_438 cf_438 = true := by
  decide +kernel

theorem cert_463 : checkPureLinearCFCert dict79Exec word_463 ms_463 cf_463 eqR_463 eqI_463 lbl_463 = true := by
  decide +kernel

theorem cert_468 : checkPureLinearCMCert dict79Exec word_468 ms_468 cf_468 eqR_468 eqI_468 lbl_468 = true := by
  decide +kernel

theorem cert_475 : checkPureLinearCFCert dict79Exec word_475 ms_475 cf_475 eqR_475 eqI_475 lbl_475 = true := by
  decide +kernel

theorem cert_482 : checkPureLinearDCert dict79Exec word_482 cf_482 = true := by
  decide +kernel

theorem cert_521 : checkPureLinearCFCert dict79Exec word_521 ms_521 cf_521 eqR_521 eqI_521 lbl_521 = true := by
  decide +kernel

theorem cert_584 : checkPureLinearCFCert dict79Exec word_584 ms_584 cf_584 eqR_584 eqI_584 lbl_584 = true := by
  decide +kernel

theorem cert_626 : checkPureLinearCFCert dict79Exec word_626 ms_626 cf_626 eqR_626 eqI_626 lbl_626 = true := by
  decide +kernel

theorem cert_627 : checkPureLinearDCert dict79Exec word_627 cf_627 = true := by
  decide +kernel

end PureCerts633
