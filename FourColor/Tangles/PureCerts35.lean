import PureTangleKempe
import FastTangleData633

/-!
# PureCerts35 (Tier C, 1 configs, 115 total Kempe rounds, zero-snapshot)
-/

namespace PureCerts633
open PureTangleKempe FastTangleData633

set_option maxRecDepth 2000000
set_option maxHeartbeats 0

theorem cert_612 : checkPureLinearCMCert dict79Exec word_612 ms_612 cf_612 eqR_612 eqI_612 lbl_612 = true := by
  decide +kernel

end PureCerts633
