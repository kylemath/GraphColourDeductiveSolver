import PureTangleKempe
import FastTangleData633

/-!
# PureCerts36 (Tier C, 5 configs, 83 total Kempe rounds, zero-snapshot)
-/

namespace PureCerts633
open PureTangleKempe FastTangleData633

set_option maxRecDepth 2000000
set_option maxHeartbeats 0

theorem cert_109 : checkPureLinearDCert dict79Exec word_109 cf_109 = true := by
  decide +kernel

theorem cert_286 : checkPureLinearCFCert dict79Exec word_286 ms_286 cf_286 eqR_286 eqI_286 lbl_286 = true := by
  decide +kernel

theorem cert_310 : checkPureLinearCFCert dict79Exec word_310 ms_310 cf_310 eqR_310 eqI_310 lbl_310 = true := by
  decide +kernel

theorem cert_495 : checkPureLinearDCert dict79Exec word_495 cf_495 = true := by
  decide +kernel

theorem cert_629 : checkPureLinearCFCert dict79Exec word_629 ms_629 cf_629 eqR_629 eqI_629 lbl_629 = true := by
  decide +kernel

end PureCerts633
