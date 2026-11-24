import PureTangleKempe
import FastTangleData633

/-!
# PureCerts40 (Tier C, 5 configs, 83 total Kempe rounds, zero-snapshot)
-/

namespace PureCerts633
open PureTangleKempe FastTangleData633

set_option maxRecDepth 2000000
set_option maxHeartbeats 0

theorem cert_215 : checkPureLinearCMCert dict79Exec word_215 ms_215 cf_215 eqR_215 eqI_215 lbl_215 = true := by
  decide +kernel

theorem cert_277 : checkPureLinearCFCert dict79Exec word_277 ms_277 cf_277 eqR_277 eqI_277 lbl_277 = true := by
  decide +kernel

theorem cert_486 : checkPureLinearDCert dict79Exec word_486 cf_486 = true := by
  decide +kernel

theorem cert_504 : checkPureLinearCFCert dict79Exec word_504 ms_504 cf_504 eqR_504 eqI_504 lbl_504 = true := by
  decide +kernel

theorem cert_510 : checkPureLinearCFCert dict79Exec word_510 ms_510 cf_510 eqR_510 eqI_510 lbl_510 = true := by
  decide +kernel

end PureCerts633
