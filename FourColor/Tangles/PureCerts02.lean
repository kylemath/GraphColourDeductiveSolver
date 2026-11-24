import PureTangleKempe
import FastTangleData633

/-!
# PureCerts02 (Tier A, 17 configs, 171 total Kempe rounds, zero-snapshot)
-/

namespace PureCerts633
open PureTangleKempe FastTangleData633

set_option maxRecDepth 2000000
set_option maxHeartbeats 0

theorem cert_25 : checkPureLinearCFCert dict79Exec word_25 ms_25 cf_25 eqR_25 eqI_25 lbl_25 = true := by
  decide +kernel

theorem cert_32 : checkPureLinearDCert dict79Exec word_32 cf_32 = true := by
  decide +kernel

theorem cert_43 : checkPureLinearDCert dict79Exec word_43 cf_43 = true := by
  decide +kernel

theorem cert_45 : checkPureLinearDCert dict79Exec word_45 cf_45 = true := by
  decide +kernel

theorem cert_55 : checkPureLinearCFCert dict79Exec word_55 ms_55 cf_55 eqR_55 eqI_55 lbl_55 = true := by
  decide +kernel

theorem cert_84 : checkPureLinearDCert dict79Exec word_84 cf_84 = true := by
  decide +kernel

theorem cert_152 : checkPureLinearCFCert dict79Exec word_152 ms_152 cf_152 eqR_152 eqI_152 lbl_152 = true := by
  decide +kernel

theorem cert_370 : checkPureLinearCMCert dict79Exec word_370 ms_370 cf_370 eqR_370 eqI_370 lbl_370 = true := by
  decide +kernel

theorem cert_374 : checkPureLinearDCert dict79Exec word_374 cf_374 = true := by
  decide +kernel

theorem cert_402 : checkPureLinearCFCert dict79Exec word_402 ms_402 cf_402 eqR_402 eqI_402 lbl_402 = true := by
  decide +kernel

theorem cert_406 : checkPureLinearDCert dict79Exec word_406 cf_406 = true := by
  decide +kernel

theorem cert_412 : checkPureLinearCFCert dict79Exec word_412 ms_412 cf_412 eqR_412 eqI_412 lbl_412 = true := by
  decide +kernel

theorem cert_419 : checkPureLinearDCert dict79Exec word_419 cf_419 = true := by
  decide +kernel

theorem cert_422 : checkPureLinearDCert dict79Exec word_422 cf_422 = true := by
  decide +kernel

theorem cert_426 : checkPureLinearCFCert dict79Exec word_426 ms_426 cf_426 eqR_426 eqI_426 lbl_426 = true := by
  decide +kernel

theorem cert_573 : checkPureLinearDCert dict79Exec word_573 cf_573 = true := by
  decide +kernel

theorem cert_574 : checkPureLinearCMCert dict79Exec word_574 ms_574 cf_574 eqR_574 eqI_574 lbl_574 = true := by
  decide +kernel

end PureCerts633
