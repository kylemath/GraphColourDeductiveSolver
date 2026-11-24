import PureTangleKempe
import FastTangleData633

/-!
# PureCerts01 (Tier A, 17 configs, 171 total Kempe rounds, zero-snapshot)
-/

namespace PureCerts633
open PureTangleKempe FastTangleData633

set_option maxRecDepth 2000000
set_option maxHeartbeats 0

theorem cert_6 : checkPureLinearDCert dict79Exec word_6 cf_6 = true := by
  decide +kernel

theorem cert_15 : checkPureLinearDCert dict79Exec word_15 cf_15 = true := by
  decide +kernel

theorem cert_28 : checkPureLinearCMCert dict79Exec word_28 ms_28 cf_28 eqR_28 eqI_28 lbl_28 = true := by
  decide +kernel

theorem cert_30 : checkPureLinearDCert dict79Exec word_30 cf_30 = true := by
  decide +kernel

theorem cert_52 : checkPureLinearDCert dict79Exec word_52 cf_52 = true := by
  decide +kernel

theorem cert_64 : checkPureLinearDCert dict79Exec word_64 cf_64 = true := by
  decide +kernel

theorem cert_131 : checkPureLinearCFCert dict79Exec word_131 ms_131 cf_131 eqR_131 eqI_131 lbl_131 = true := by
  decide +kernel

theorem cert_143 : checkPureLinearCFCert dict79Exec word_143 ms_143 cf_143 eqR_143 eqI_143 lbl_143 = true := by
  decide +kernel

theorem cert_145 : checkPureLinearCFCert dict79Exec word_145 ms_145 cf_145 eqR_145 eqI_145 lbl_145 = true := by
  decide +kernel

theorem cert_176 : checkPureLinearDCert dict79Exec word_176 cf_176 = true := by
  decide +kernel

theorem cert_250 : checkPureLinearCFCert dict79Exec word_250 ms_250 cf_250 eqR_250 eqI_250 lbl_250 = true := by
  decide +kernel

theorem cert_339 : checkPureLinearCFCert dict79Exec word_339 ms_339 cf_339 eqR_339 eqI_339 lbl_339 = true := by
  decide +kernel

theorem cert_369 : checkPureLinearDCert dict79Exec word_369 cf_369 = true := by
  decide +kernel

theorem cert_404 : checkPureLinearDCert dict79Exec word_404 cf_404 = true := by
  decide +kernel

theorem cert_405 : checkPureLinearDCert dict79Exec word_405 cf_405 = true := by
  decide +kernel

theorem cert_417 : checkPureLinearDCert dict79Exec word_417 cf_417 = true := by
  decide +kernel

theorem cert_450 : checkPureLinearDCert dict79Exec word_450 cf_450 = true := by
  decide +kernel

end PureCerts633
