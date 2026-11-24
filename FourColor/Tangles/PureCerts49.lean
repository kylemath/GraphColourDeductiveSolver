import PureTangleKempe
import FastTangleData633

/-!
# PureCerts49 (Tier C, 5 configs, 82 total Kempe rounds, zero-snapshot)
-/

namespace PureCerts633
open PureTangleKempe FastTangleData633

set_option maxRecDepth 2000000
set_option maxHeartbeats 0

theorem cert_223 : checkPureLinearDCert dict79Exec word_223 cf_223 = true := by
  decide +kernel

theorem cert_236 : checkPureLinearCFCert dict79Exec word_236 ms_236 cf_236 eqR_236 eqI_236 lbl_236 = true := by
  decide +kernel

theorem cert_530 : checkPureLinearCFCert dict79Exec word_530 ms_530 cf_530 eqR_530 eqI_530 lbl_530 = true := by
  decide +kernel

theorem cert_551 : checkPureLinearCFCert dict79Exec word_551 ms_551 cf_551 eqR_551 eqI_551 lbl_551 = true := by
  decide +kernel

theorem cert_617 : checkPureLinearCFCert dict79Exec word_617 ms_617 cf_617 eqR_617 eqI_617 lbl_617 = true := by
  decide +kernel

end PureCerts633
