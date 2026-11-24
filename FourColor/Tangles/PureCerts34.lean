import PureTangleKempe
import FastTangleData633

/-!
# PureCerts34 (Tier C_light, 7 configs, 49 total Kempe rounds, zero-snapshot)
-/

namespace PureCerts633
open PureTangleKempe FastTangleData633

set_option maxRecDepth 2000000
set_option maxHeartbeats 0

theorem cert_237 : checkPureLinearDCert dict79Exec word_237 cf_237 = true := by
  decide +kernel

theorem cert_240 : checkPureTraceDCert wheelDict4Exec tword_240 cf_240 = true := by
  decide +kernel

theorem cert_312 : checkPureLinearDCert dict79Exec word_312 cf_312 = true := by
  decide +kernel

theorem cert_314 : checkPureLinearCFCert dict79Exec word_314 ms_314 cf_314 eqR_314 eqI_314 lbl_314 = true := by
  decide +kernel

theorem cert_315 : checkPureLinearDCert dict79Exec word_315 cf_315 = true := by
  decide +kernel

theorem cert_316 : checkPureLinearDCert dict79Exec word_316 cf_316 = true := by
  decide +kernel

theorem cert_553 : checkPureLinearCFCert dict79Exec word_553 ms_553 cf_553 eqR_553 eqI_553 lbl_553 = true := by
  decide +kernel

end PureCerts633
