import PureTangleKempe
import FastTangleData633

/-! # PureCerts53 (5 configs, unified `SingleRuleK3.K3Prog` + Kempe, zero-snapshot) -/

namespace PureCerts633
open PureTangleKempe FastTangleData633

set_option maxRecDepth 2000000
set_option maxHeartbeats 0

theorem cert_231 : checkPureCCert cf_231 eqR_231 eqI_231 lbl_231 = true := by
  decide +kernel

theorem cert_285 : checkPureCCert cf_285 eqR_285 eqI_285 lbl_285 = true := by
  decide +kernel

theorem cert_306 : checkPureCCert cf_306 eqR_306 eqI_306 lbl_306 = true := by
  decide +kernel

theorem cert_320 : checkPureCCert cf_320 eqR_320 eqI_320 lbl_320 = true := by
  decide +kernel

theorem cert_620 : checkPureCCert cf_620 eqR_620 eqI_620 lbl_620 = true := by
  decide +kernel

end PureCerts633
