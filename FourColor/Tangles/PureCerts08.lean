import PureTangleKempe
import FastTangleData633

/-!
# PureCerts08 (Tier A, 17 configs, 171 total Kempe rounds, zero-snapshot)
-/

namespace PureCerts633
open PureTangleKempe FastTangleData633

set_option maxRecDepth 2000000
set_option maxHeartbeats 0

theorem cert_4 : checkPureLinearDCert dict79Exec word_4 cf_4 = true := by
  decide +kernel

theorem cert_17 : checkPureLinearDCert dict79Exec word_17 cf_17 = true := by
  decide +kernel

theorem cert_27 : checkPureLinearDCert dict79Exec word_27 cf_27 = true := by
  decide +kernel

theorem cert_62 : checkPureLinearCFCert dict79Exec word_62 ms_62 cf_62 eqR_62 eqI_62 lbl_62 = true := by
  decide +kernel

theorem cert_66 : checkPureLinearDCert dict79Exec word_66 cf_66 = true := by
  decide +kernel

theorem cert_96 : checkPureLinearDCert dict79Exec word_96 cf_96 = true := by
  decide +kernel

theorem cert_108 : checkPureTraceDCert wheelDict4Exec tword_108 cf_108 = true := by
  decide +kernel

theorem cert_142 : checkPureLinearCMCert dict79Exec word_142 ms_142 cf_142 eqR_142 eqI_142 lbl_142 = true := by
  decide +kernel

theorem cert_249 : checkPureLinearCFCert dict79Exec word_249 ms_249 cf_249 eqR_249 eqI_249 lbl_249 = true := by
  decide +kernel

theorem cert_328 : checkPureLinearDCert dict79Exec word_328 cf_328 = true := by
  decide +kernel

theorem cert_329 : checkPureLinearCMCert dict79Exec word_329 ms_329 cf_329 eqR_329 eqI_329 lbl_329 = true := by
  decide +kernel

theorem cert_362 : checkPureLinearDCert dict79Exec word_362 cf_362 = true := by
  decide +kernel

theorem cert_368 : checkPureLinearCFCert dict79Exec word_368 ms_368 cf_368 eqR_368 eqI_368 lbl_368 = true := by
  decide +kernel

theorem cert_388 : checkPureLinearDCert dict79Exec word_388 cf_388 = true := by
  decide +kernel

theorem cert_415 : checkPureLinearDCert dict79Exec word_415 cf_415 = true := by
  decide +kernel

theorem cert_427 : checkPureLinearCFCert dict79Exec word_427 ms_427 cf_427 eqR_427 eqI_427 lbl_427 = true := by
  decide +kernel

theorem cert_570 : checkPureLinearDCert dict79Exec word_570 cf_570 = true := by
  decide +kernel

end PureCerts633
