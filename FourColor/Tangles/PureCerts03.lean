import PureTangleKempe
import FastTangleData633

/-!
# PureCerts03 (Tier A, 17 configs, 169 total Kempe rounds, zero-snapshot)
-/

namespace PureCerts633
open PureTangleKempe FastTangleData633

set_option maxRecDepth 2000000
set_option maxHeartbeats 0

theorem cert_12 : checkPureLinearDCert dict79Exec word_12 cf_12 = true := by
  decide +kernel

theorem cert_21 : checkPureLinearDCert dict79Exec word_21 cf_21 = true := by
  decide +kernel

theorem cert_33 : checkPureLinearCFCert dict79Exec word_33 ms_33 cf_33 eqR_33 eqI_33 lbl_33 = true := by
  decide +kernel

theorem cert_37 : checkPureLinearDCert dict79Exec word_37 cf_37 = true := by
  decide +kernel

theorem cert_51 : checkPureLinearCFCert dict79Exec word_51 ms_51 cf_51 eqR_51 eqI_51 lbl_51 = true := by
  decide +kernel

theorem cert_80 : checkPureLinearDCert dict79Exec word_80 cf_80 = true := by
  decide +kernel

theorem cert_99 : checkPureTraceDCert wheelDict4Exec tword_99 cf_99 = true := by
  decide +kernel

theorem cert_120 : checkPureLinearDCert dict79Exec word_120 cf_120 = true := by
  decide +kernel

theorem cert_147 : checkPureLinearCFCert dict79Exec word_147 ms_147 cf_147 eqR_147 eqI_147 lbl_147 = true := by
  decide +kernel

theorem cert_158 : checkPureLinearCFCert dict79Exec word_158 ms_158 cf_158 eqR_158 eqI_158 lbl_158 = true := by
  decide +kernel

theorem cert_174 : checkPureLinearDCert dict79Exec word_174 cf_174 = true := by
  decide +kernel

theorem cert_245 : checkPureLinearCFCert dict79Exec word_245 ms_245 cf_245 eqR_245 eqI_245 lbl_245 = true := by
  decide +kernel

theorem cert_332 : checkPureLinearDCert dict79Exec word_332 cf_332 = true := by
  decide +kernel

theorem cert_338 : checkPureLinearCFCert dict79Exec word_338 ms_338 cf_338 eqR_338 eqI_338 lbl_338 = true := by
  decide +kernel

theorem cert_344 : checkPureLinearCFCert dict79Exec word_344 ms_344 cf_344 eqR_344 eqI_344 lbl_344 = true := by
  decide +kernel

theorem cert_360 : checkPureLinearDCert dict79Exec word_360 cf_360 = true := by
  decide +kernel

theorem cert_386 : checkPureLinearDCert dict79Exec word_386 cf_386 = true := by
  decide +kernel

end PureCerts633
