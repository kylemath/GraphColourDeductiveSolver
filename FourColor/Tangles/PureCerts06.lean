import PureTangleKempe
import FastTangleData633

/-!
# PureCerts06 (Tier A, 17 configs, 160 total Kempe rounds, zero-snapshot)
-/

namespace PureCerts633
open PureTangleKempe FastTangleData633

set_option maxRecDepth 2000000
set_option maxHeartbeats 0

theorem cert_0 : checkPureLinearDCert dict79Exec word_0 cf_0 = true := by
  decide +kernel

theorem cert_18 : checkPureBowtieDCert dict79Exec bword_18 cf_18 = true := by
  decide +kernel

theorem cert_39 : checkPureLinearCMCert dict79Exec word_39 ms_39 cf_39 eqR_39 eqI_39 lbl_39 = true := by
  decide +kernel

theorem cert_40 : checkPureLinearDCert dict79Exec word_40 cf_40 = true := by
  decide +kernel

theorem cert_98 : checkPureLinearDCert dict79Exec word_98 cf_98 = true := by
  decide +kernel

theorem cert_104 : checkPureTraceDCert wheelDict4Exec tword_104 cf_104 = true := by
  decide +kernel

theorem cert_118 : checkPureLinearCFCert dict79Exec word_118 ms_118 cf_118 eqR_118 eqI_118 lbl_118 = true := by
  decide +kernel

theorem cert_150 : checkPureLinearDCert dict79Exec word_150 cf_150 = true := by
  decide +kernel

theorem cert_157 : checkPureLinearDCert dict79Exec word_157 cf_157 = true := by
  decide +kernel

theorem cert_172 : checkPureLinearDCert dict79Exec word_172 cf_172 = true := by
  decide +kernel

theorem cert_354 : checkPureLinearDCert dict79Exec word_354 cf_354 = true := by
  decide +kernel

theorem cert_365 : checkPureLinearCFCert dict79Exec word_365 ms_365 cf_365 eqR_365 eqI_365 lbl_365 = true := by
  decide +kernel

theorem cert_392 : checkPureBowtieDCert dict79Exec bword_392 cf_392 = true := by
  decide +kernel

theorem cert_410 : checkPureLinearCFCert dict79Exec word_410 ms_410 cf_410 eqR_410 eqI_410 lbl_410 = true := by
  decide +kernel

theorem cert_421 : checkPureLinearDCert dict79Exec word_421 cf_421 = true := by
  decide +kernel

theorem cert_452 : checkPureLinearDCert dict79Exec word_452 cf_452 = true := by
  decide +kernel

theorem cert_559 : checkPureLinearDCert dict79Exec word_559 cf_559 = true := by
  decide +kernel

end PureCerts633
