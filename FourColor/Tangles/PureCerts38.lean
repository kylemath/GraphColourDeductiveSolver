import PureTangleKempe
import FastTangleData633

/-!
# PureCerts38 (Tier C, 5 configs, 83 total Kempe rounds, zero-snapshot)
-/

namespace PureCerts633
open PureTangleKempe FastTangleData633

set_option maxRecDepth 2000000
set_option maxHeartbeats 0

theorem cert_206 : checkPureLinearCMCert dict79Exec word_206 ms_206 cf_206 eqR_206 eqI_206 lbl_206 = true := by
  decide +kernel

theorem cert_230 : checkPureLinearCFCert dict79Exec word_230 ms_230 cf_230 eqR_230 eqI_230 lbl_230 = true := by
  decide +kernel

theorem cert_290 : checkPureLinearCFCert dict79Exec word_290 ms_290 cf_290 eqR_290 eqI_290 lbl_290 = true := by
  decide +kernel

theorem cert_304 : checkPureLinearCFCert dict79Exec word_304 ms_304 cf_304 eqR_304 eqI_304 lbl_304 = true := by
  decide +kernel

theorem cert_531 : checkPureLinearCFCert dict79Exec word_531 ms_531 cf_531 eqR_531 eqI_531 lbl_531 = true := by
  decide +kernel

end PureCerts633
