import PureTangleKempe
import FastTangleData633

/-! # PureCerts34 (7 configs, unified `SingleRuleK3.K3Prog` + Kempe, zero-snapshot) -/

namespace PureCerts633
open PureTangleKempe FastTangleData633

set_option maxRecDepth 2000000
set_option maxHeartbeats 0

theorem cert_237 : checkPureDCert dprog_237 cf_237 = true := by
  decide +kernel

theorem cert_240 : checkPureDCert dprog_240 cf_240 = true := by
  decide +kernel

theorem cert_312 : checkPureDCert dprog_312 cf_312 = true := by
  decide +kernel

theorem cert_314 : checkPureCCert dprog_314 cprog_314 cf_314 eqR_314 eqI_314 lbl_314 = true := by
  decide +kernel

theorem cert_315 : checkPureDCert dprog_315 cf_315 = true := by
  decide +kernel

theorem cert_316 : checkPureDCert dprog_316 cf_316 = true := by
  decide +kernel

theorem cert_553 : checkPureCCert dprog_553 cprog_553 cf_553 eqR_553 eqI_553 lbl_553 = true := by
  decide +kernel

end PureCerts633
