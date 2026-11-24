import PureTangleKempe
import FastTangleData633

/-!
# PureCerts62 (Tier C, 4 configs, 72 total Kempe rounds, zero-snapshot)
-/

namespace PureCerts633
open PureTangleKempe FastTangleData633

set_option maxRecDepth 2000000
set_option maxHeartbeats 0

theorem cert_232 : checkPureLinearCFCert dict79Exec word_232 ms_232 cf_232 eqR_232 eqI_232 lbl_232 = true := by
  decide +kernel

theorem cert_291 : checkPureLinearCFCert dict79Exec word_291 ms_291 cf_291 eqR_291 eqI_291 lbl_291 = true := by
  decide +kernel

theorem cert_494 : checkPureLinearDCert dict79Exec word_494 cf_494 = true := by
  decide +kernel

theorem cert_613 : checkPureLinearCFCert dict79Exec word_613 ms_613 cf_613 eqR_613 eqI_613 lbl_613 = true := by
  decide +kernel

end PureCerts633
