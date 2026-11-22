import PureTangleKempe
import FastTangleData633

/-!
# PureCerts34 (Tier C_light, 7 configs, 49 total Kempe rounds, chunked=false)
-/

namespace PureCerts633
open PureTangleKempe FastTangleData633

theorem cert_237 : checkPureLinearDCert dict79Exec word_237 cf_237 = true := by
  decide +kernel

theorem cert_240 : checkPureWheelDCert cf_240 = true := by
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
