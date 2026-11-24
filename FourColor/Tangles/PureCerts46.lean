import PureTangleKempe
import FastTangleData633

/-!
# PureCerts46 (Tier C, 5 configs, 83 total Kempe rounds, zero-snapshot)
-/

namespace PureCerts633
open PureTangleKempe FastTangleData633

set_option maxRecDepth 2000000
set_option maxHeartbeats 0

theorem cert_224 : checkPureLinearDCert dict79Exec word_224 cf_224 = true := by
  decide +kernel

theorem cert_228 : checkPureLinearCFCert dict79Exec word_228 ms_228 cf_228 eqR_228 eqI_228 lbl_228 = true := by
  decide +kernel

theorem cert_299 : checkPureLinearCFCert dict79Exec word_299 ms_299 cf_299 eqR_299 eqI_299 lbl_299 = true := by
  decide +kernel

theorem cert_533 : checkPureLinearCFCert dict79Exec word_533 ms_533 cf_533 eqR_533 eqI_533 lbl_533 = true := by
  decide +kernel

theorem cert_549 : checkPureLinearCFCert dict79Exec word_549 ms_549 cf_549 eqR_549 eqI_549 lbl_549 = true := by
  decide +kernel

end PureCerts633
