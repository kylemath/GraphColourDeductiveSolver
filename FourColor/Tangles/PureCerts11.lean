import PureTangleKempe
import FastTangleData633

/-!
# PureCerts11 (Tier A, 17 configs, 183 total Kempe rounds, zero-snapshot)
-/

namespace PureCerts633
open PureTangleKempe FastTangleData633

set_option maxRecDepth 2000000
set_option maxHeartbeats 0

theorem cert_3 : checkPureLinearCMCert dict79Exec word_3 ms_3 cf_3 eqR_3 eqI_3 lbl_3 = true := by
  decide +kernel

theorem cert_38 : checkPureLinearCMCert dict79Exec word_38 ms_38 cf_38 eqR_38 eqI_38 lbl_38 = true := by
  decide +kernel

theorem cert_41 : checkPureLinearCFCert dict79Exec word_41 ms_41 cf_41 eqR_41 eqI_41 lbl_41 = true := by
  decide +kernel

theorem cert_54 : checkPureLinearCFCert dict79Exec word_54 ms_54 cf_54 eqR_54 eqI_54 lbl_54 = true := by
  decide +kernel

theorem cert_92 : checkPureLinearDCert dict79Exec word_92 cf_92 = true := by
  decide +kernel

theorem cert_97 : checkPureLinearDCert dict79Exec word_97 cf_97 = true := by
  decide +kernel

theorem cert_122 : checkPureLinearCFCert dict79Exec word_122 ms_122 cf_122 eqR_122 eqI_122 lbl_122 = true := by
  decide +kernel

theorem cert_129 : checkPureLinearDCert dict79Exec word_129 cf_129 = true := by
  decide +kernel

theorem cert_138 : checkPureLinearCFCert dict79Exec word_138 ms_138 cf_138 eqR_138 eqI_138 lbl_138 = true := by
  decide +kernel

theorem cert_149 : checkPureLinearDCert dict79Exec word_149 cf_149 = true := by
  decide +kernel

theorem cert_155 : checkPureLinearDCert dict79Exec word_155 cf_155 = true := by
  decide +kernel

theorem cert_325 : checkPureLinearDCert dict79Exec word_325 cf_325 = true := by
  decide +kernel

theorem cert_327 : checkPureLinearCFCert dict79Exec word_327 ms_327 cf_327 eqR_327 eqI_327 lbl_327 = true := by
  decide +kernel

theorem cert_364 : checkPureLinearCFCert dict79Exec word_364 ms_364 cf_364 eqR_364 eqI_364 lbl_364 = true := by
  decide +kernel

theorem cert_413 : checkPureLinearDCert dict79Exec word_413 cf_413 = true := by
  decide +kernel

theorem cert_428 : checkPureLinearDCert dict79Exec word_428 cf_428 = true := by
  decide +kernel

theorem cert_522 : checkPureLinearDCert dict79Exec word_522 cf_522 = true := by
  decide +kernel

end PureCerts633
