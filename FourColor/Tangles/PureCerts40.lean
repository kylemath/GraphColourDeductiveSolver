import PureTangleKempe
import FastTangleData633

/-! # PureCerts40 (5 configs, unified `SingleRuleK3.K3Prog` + Kempe, zero-snapshot) -/

namespace PureCerts633
open PureTangleKempe FastTangleData633

set_option maxRecDepth 2000000
set_option maxHeartbeats 0

theorem cert_215 : checkPureCCert cf_215 eqR_215 eqI_215 lbl_215 = true := by
  decide +kernel

theorem cert_277 : checkPureCCert cf_277 eqR_277 eqI_277 lbl_277 = true := by
  decide +kernel

theorem cert_486 : checkPureDCert cf_486 = true := by
  decide +kernel

theorem cert_504 : checkPureCCert cf_504 eqR_504 eqI_504 lbl_504 = true := by
  decide +kernel

theorem cert_510 : checkPureCCert cf_510 eqR_510 eqI_510 lbl_510 = true := by
  decide +kernel

end PureCerts633
