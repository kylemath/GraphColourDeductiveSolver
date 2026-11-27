import PureTangleKempe
import FastTangleData633

/-! # PureCerts24 (12 configs, unified `SingleRuleK3.K3Prog` + Kempe, zero-snapshot) -/

namespace PureCerts633
open PureTangleKempe FastTangleData633

set_option maxRecDepth 2000000
set_option maxHeartbeats 0

theorem cert_103 : checkPureCCert cf_103 eqR_103 eqI_103 lbl_103 = true := by
  decide +kernel

theorem cert_165 : checkPureCCert cf_165 eqR_165 eqI_165 lbl_165 = true := by
  decide +kernel

theorem cert_180 : checkPureCCert cf_180 eqR_180 eqI_180 lbl_180 = true := by
  decide +kernel

theorem cert_188 : checkPureCCert cf_188 eqR_188 eqI_188 lbl_188 = true := by
  decide +kernel

theorem cert_204 : checkPureCCert cf_204 eqR_204 eqI_204 lbl_204 = true := by
  decide +kernel

theorem cert_260 : checkPureCCert cf_260 eqR_260 eqI_260 lbl_260 = true := by
  decide +kernel

theorem cert_264 : checkPureCCert cf_264 eqR_264 eqI_264 lbl_264 = true := by
  decide +kernel

theorem cert_394 : checkPureDCert cf_394 = true := by
  decide +kernel

theorem cert_435 : checkPureCCert cf_435 eqR_435 eqI_435 lbl_435 = true := by
  decide +kernel

theorem cert_544 : checkPureCCert cf_544 eqR_544 eqI_544 lbl_544 = true := by
  decide +kernel

theorem cert_564 : checkPureDCert cf_564 = true := by
  decide +kernel

theorem cert_600 : checkPureCCert cf_600 eqR_600 eqI_600 lbl_600 = true := by
  decide +kernel

end PureCerts633
