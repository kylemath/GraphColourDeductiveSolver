import PureTangleKempe
import FastTangleData633

/-!
# PureCerts41 (Tier C, 4 configs, 83 total Kempe rounds, zero-snapshot)
-/

namespace PureCerts633
open PureTangleKempe FastTangleData633

set_option maxRecDepth 2000000
set_option maxHeartbeats 0

theorem cert_218 : checkPureLinearCFCert dict79Exec word_218 ms_218 cf_218 eqR_218 eqI_218 lbl_218 = true := by
  decide +kernel

theorem cert_500 : checkPureLinearCFCert dict79Exec word_500 ms_500 cf_500 eqR_500 eqI_500 lbl_500 = true := by
  decide +kernel

theorem cert_540 : checkPureLinearCFCert dict79Exec word_540 ms_540 cf_540 eqR_540 eqI_540 lbl_540 = true := by
  decide +kernel

theorem cert_547 : checkPureLinearDCert dict79Exec word_547 cf_547 = true := by
  decide +kernel

end PureCerts633
