import PureTangleKempe
import FastTangleData633

/-!
# PureCerts14 (Tier A, 16 configs, 157 total Kempe rounds, zero-snapshot)
-/

namespace PureCerts633
open PureTangleKempe FastTangleData633

set_option maxRecDepth 2000000
set_option maxHeartbeats 0

theorem cert_60 : checkPureLinearDCert dict79Exec word_60 cf_60 = true := by
  decide +kernel

theorem cert_76 : checkPureBowtieDCert dict79Exec bword_76 cf_76 = true := by
  decide +kernel

theorem cert_81 : checkPureLinearDCert dict79Exec word_81 cf_81 = true := by
  decide +kernel

theorem cert_126 : checkPureLinearCFCert dict79Exec word_126 ms_126 cf_126 eqR_126 eqI_126 lbl_126 = true := by
  decide +kernel

theorem cert_330 : checkPureLinearDCert dict79Exec word_330 cf_330 = true := by
  decide +kernel

theorem cert_346 : checkPureLinearCMCert dict79Exec word_346 ms_346 cf_346 eqR_346 eqI_346 lbl_346 = true := by
  decide +kernel

theorem cert_367 : checkPureLinearCFCert dict79Exec word_367 ms_367 cf_367 eqR_367 eqI_367 lbl_367 = true := by
  decide +kernel

theorem cert_391 : checkPureBowtieDCert dict79Exec bword_391 cf_391 = true := by
  decide +kernel

theorem cert_408 : checkPureLinearDCert dict79Exec word_408 cf_408 = true := by
  decide +kernel

theorem cert_409 : checkPureLinearCFCert dict79Exec word_409 ms_409 cf_409 eqR_409 eqI_409 lbl_409 = true := by
  decide +kernel

theorem cert_418 : checkPureLinearCFCert dict79Exec word_418 ms_418 cf_418 eqR_418 eqI_418 lbl_418 = true := by
  decide +kernel

theorem cert_432 : checkPureLinearCFCert dict79Exec word_432 ms_432 cf_432 eqR_432 eqI_432 lbl_432 = true := by
  decide +kernel

theorem cert_451 : checkPureLinearCFCert dict79Exec word_451 ms_451 cf_451 eqR_451 eqI_451 lbl_451 = true := by
  decide +kernel

theorem cert_461 : checkPureLinearCMCert dict79Exec word_461 ms_461 cf_461 eqR_461 eqI_461 lbl_461 = true := by
  decide +kernel

theorem cert_567 : checkPureLinearDCert dict79Exec word_567 cf_567 = true := by
  decide +kernel

theorem cert_579 : checkPureLinearDCert dict79Exec word_579 cf_579 = true := by
  decide +kernel

end PureCerts633
