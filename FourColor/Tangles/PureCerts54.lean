import PureTangleKempe
import FastTangleData633

/-!
# PureCerts54 (Tier C, 5 configs, 82 total Kempe rounds, zero-snapshot)
-/

namespace PureCerts633
open PureTangleKempe FastTangleData633

set_option maxRecDepth 2000000
set_option maxHeartbeats 0

theorem cert_233 : checkPureLinearCFCert dict79Exec word_233 ms_233 cf_233 eqR_233 eqI_233 lbl_233 = true := by
  decide +kernel

theorem cert_298 : checkPureLinearCFCert dict79Exec word_298 ms_298 cf_298 eqR_298 eqI_298 lbl_298 = true := by
  decide +kernel

theorem cert_321 : checkPureLinearCFCert dict79Exec word_321 ms_321 cf_321 eqR_321 eqI_321 lbl_321 = true := by
  decide +kernel

theorem cert_400 : checkPureLinearDCert dict79Exec word_400 cf_400 = true := by
  decide +kernel

theorem cert_534 : checkPureLinearCFCert dict79Exec word_534 ms_534 cf_534 eqR_534 eqI_534 lbl_534 = true := by
  decide +kernel

end PureCerts633
