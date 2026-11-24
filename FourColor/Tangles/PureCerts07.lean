import PureTangleKempe
import FastTangleData633

/-!
# PureCerts07 (Tier A, 17 configs, 173 total Kempe rounds, zero-snapshot)
-/

namespace PureCerts633
open PureTangleKempe FastTangleData633

set_option maxRecDepth 2000000
set_option maxHeartbeats 0

theorem cert_11 : checkPureTraceDCert wheelDict4Exec tword_11 cf_11 = true := by
  decide +kernel

theorem cert_29 : checkPureLinearDCert dict79Exec word_29 cf_29 = true := by
  decide +kernel

theorem cert_31 : checkPureLinearCFCert dict79Exec word_31 ms_31 cf_31 eqR_31 eqI_31 lbl_31 = true := by
  decide +kernel

theorem cert_50 : checkPureLinearDCert dict79Exec word_50 cf_50 = true := by
  decide +kernel

theorem cert_63 : checkPureLinearCMCert dict79Exec word_63 ms_63 cf_63 eqR_63 eqI_63 lbl_63 = true := by
  decide +kernel

theorem cert_134 : checkPureLinearCFCert dict79Exec word_134 ms_134 cf_134 eqR_134 eqI_134 lbl_134 = true := by
  decide +kernel

theorem cert_139 : checkPureLinearCFCert dict79Exec word_139 ms_139 cf_139 eqR_139 eqI_139 lbl_139 = true := by
  decide +kernel

theorem cert_153 : checkPureLinearDCert dict79Exec word_153 cf_153 = true := by
  decide +kernel

theorem cert_246 : checkPureLinearDCert dict79Exec word_246 cf_246 = true := by
  decide +kernel

theorem cert_341 : checkPureLinearCFCert dict79Exec word_341 ms_341 cf_341 eqR_341 eqI_341 lbl_341 = true := by
  decide +kernel

theorem cert_349 : checkPureLinearDCert dict79Exec word_349 cf_349 = true := by
  decide +kernel

theorem cert_358 : checkPureLinearCFCert dict79Exec word_358 ms_358 cf_358 eqR_358 eqI_358 lbl_358 = true := by
  decide +kernel

theorem cert_390 : checkPureBowtieDCert dict79Exec bword_390 cf_390 = true := by
  decide +kernel

theorem cert_572 : checkPureLinearDCert dict79Exec word_572 cf_572 = true := by
  decide +kernel

theorem cert_581 : checkPureLinearCFCert dict79Exec word_581 ms_581 cf_581 eqR_581 eqI_581 lbl_581 = true := by
  decide +kernel

theorem cert_591 : checkPureLinearCFCert dict79Exec word_591 ms_591 cf_591 eqR_591 eqI_591 lbl_591 = true := by
  decide +kernel

theorem cert_623 : checkPureLinearDCert dict79Exec word_623 cf_623 = true := by
  decide +kernel

end PureCerts633
