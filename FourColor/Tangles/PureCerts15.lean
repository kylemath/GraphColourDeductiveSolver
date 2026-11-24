import PureTangleKempe
import FastTangleData633

/-!
# PureCerts15 (Tier A, 16 configs, 162 total Kempe rounds, zero-snapshot)
-/

namespace PureCerts633
open PureTangleKempe FastTangleData633

set_option maxRecDepth 2000000
set_option maxHeartbeats 0

theorem cert_5 : checkPureLinearDCert dict79Exec word_5 cf_5 = true := by
  decide +kernel

theorem cert_113 : checkPureLinearCFCert dict79Exec word_113 ms_113 cf_113 eqR_113 eqI_113 lbl_113 = true := by
  decide +kernel

theorem cert_128 : checkPureLinearCFCert dict79Exec word_128 ms_128 cf_128 eqR_128 eqI_128 lbl_128 = true := by
  decide +kernel

theorem cert_133 : checkPureLinearDCert dict79Exec word_133 cf_133 = true := by
  decide +kernel

theorem cert_334 : checkPureLinearDCert dict79Exec word_334 cf_334 = true := by
  decide +kernel

theorem cert_351 : checkPureLinearDCert dict79Exec word_351 cf_351 = true := by
  decide +kernel

theorem cert_411 : checkPureLinearCFCert dict79Exec word_411 ms_411 cf_411 eqR_411 eqI_411 lbl_411 = true := by
  decide +kernel

theorem cert_420 : checkPureLinearDCert dict79Exec word_420 cf_420 = true := by
  decide +kernel

theorem cert_429 : checkPureLinearCFCert dict79Exec word_429 ms_429 cf_429 eqR_429 eqI_429 lbl_429 = true := by
  decide +kernel

theorem cert_442 : checkPureLinearCFCert dict79Exec word_442 ms_442 cf_442 eqR_442 eqI_442 lbl_442 = true := by
  decide +kernel

theorem cert_462 : checkPureLinearCMCert dict79Exec word_462 ms_462 cf_462 eqR_462 eqI_462 lbl_462 = true := by
  decide +kernel

theorem cert_484 : checkPureLinearDCert dict79Exec word_484 cf_484 = true := by
  decide +kernel

theorem cert_507 : checkPureLinearCFCert dict79Exec word_507 ms_507 cf_507 eqR_507 eqI_507 lbl_507 = true := by
  decide +kernel

theorem cert_568 : checkPureLinearDCert dict79Exec word_568 cf_568 = true := by
  decide +kernel

theorem cert_580 : checkPureLinearDCert dict79Exec word_580 cf_580 = true := by
  decide +kernel

theorem cert_582 : checkPureLinearDCert dict79Exec word_582 cf_582 = true := by
  decide +kernel

end PureCerts633
