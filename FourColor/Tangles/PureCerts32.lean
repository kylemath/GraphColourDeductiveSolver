import PureTangleKempe
import FastTangleData633

/-!
# PureCerts32 (Tier B, 12 configs, 185 total Kempe rounds, zero-snapshot)
-/

namespace PureCerts633
open PureTangleKempe FastTangleData633

set_option maxRecDepth 2000000
set_option maxHeartbeats 0

theorem cert_255 : checkPureLinearCFCert dict79Exec word_255 ms_255 cf_255 eqR_255 eqI_255 lbl_255 = true := by
  decide +kernel

theorem cert_265 : checkPureLinearCFCert dict79Exec word_265 ms_265 cf_265 eqR_265 eqI_265 lbl_265 = true := by
  decide +kernel

theorem cert_267 : checkPureLinearCFCert dict79Exec word_267 ms_267 cf_267 eqR_267 eqI_267 lbl_267 = true := by
  decide +kernel

theorem cert_271 : checkPureLinearDCert dict79Exec word_271 cf_271 = true := by
  decide +kernel

theorem cert_378 : checkPureLinearCFCert dict79Exec word_378 ms_378 cf_378 eqR_378 eqI_378 lbl_378 = true := by
  decide +kernel

theorem cert_436 : checkPureLinearCFCert dict79Exec word_436 ms_436 cf_436 eqR_436 eqI_436 lbl_436 = true := by
  decide +kernel

theorem cert_439 : checkPureLinearCMCert dict79Exec word_439 ms_439 cf_439 eqR_439 eqI_439 lbl_439 = true := by
  decide +kernel

theorem cert_466 : checkPureLinearCFCert dict79Exec word_466 ms_466 cf_466 eqR_466 eqI_466 lbl_466 = true := by
  decide +kernel

theorem cert_467 : checkPureLinearCFCert dict79Exec word_467 ms_467 cf_467 eqR_467 eqI_467 lbl_467 = true := by
  decide +kernel

theorem cert_565 : checkPureLinearDCert dict79Exec word_565 cf_565 = true := by
  decide +kernel

theorem cert_586 : checkPureLinearCFCert dict79Exec word_586 ms_586 cf_586 eqR_586 eqI_586 lbl_586 = true := by
  decide +kernel

theorem cert_593 : checkPureLinearDCert dict79Exec word_593 cf_593 = true := by
  decide +kernel

end PureCerts633
