import PureTangleKempe
import FastTangleData633

/-!
# PureCerts60 (Tier C, 3 configs, 74 total Kempe rounds, zero-snapshot)
-/

namespace PureCerts633
open PureTangleKempe FastTangleData633

set_option maxRecDepth 2000000
set_option maxHeartbeats 0

theorem cert_280 : checkPureLinearCFCert dict79Exec word_280 ms_280 cf_280 eqR_280 eqI_280 lbl_280 = true := by
  decide +kernel

theorem cert_308 : checkPureLinearCFCert dict79Exec word_308 ms_308 cf_308 eqR_308 eqI_308 lbl_308 = true := by
  decide +kernel

theorem cert_496 : checkPureLinearCFCert dict79Exec word_496 ms_496 cf_496 eqR_496 eqI_496 lbl_496 = true := by
  decide +kernel

end PureCerts633
