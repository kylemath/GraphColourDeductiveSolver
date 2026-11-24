import PureTangleKempe
import FastTangleData633

/-!
# PureCerts44 (Tier C, 1 configs, 83 total Kempe rounds, zero-snapshot)
-/

namespace PureCerts633
open PureTangleKempe FastTangleData633

set_option maxRecDepth 2000000
set_option maxHeartbeats 0

theorem cert_561 : checkPureLinearCFCert dict79Exec word_561 ms_561 cf_561 eqR_561 eqI_561 lbl_561 = true := by
  decide +kernel

end PureCerts633
