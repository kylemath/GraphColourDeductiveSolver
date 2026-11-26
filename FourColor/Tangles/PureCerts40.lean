import PureTangleKempe
import FastTangleData633

/-! # PureCerts40 (5 configs, unified `SingleRuleK3.K3Prog` + Kempe, zero-snapshot) -/

namespace PureCerts633
open PureTangleKempe FastTangleData633

set_option maxRecDepth 2000000
set_option maxHeartbeats 0

theorem cert_215 : checkPureCCert dprog_215 cprog_215 cf_215 eqR_215 eqI_215 lbl_215 = true := by
  decide +kernel

theorem cert_277 : checkPureCCert dprog_277 cprog_277 cf_277 eqR_277 eqI_277 lbl_277 = true := by
  decide +kernel

theorem cert_486 : checkPureDCert dprog_486 cf_486 = true := by
  decide +kernel

theorem cert_504 : checkPureCCert dprog_504 cprog_504 cf_504 eqR_504 eqI_504 lbl_504 = true := by
  decide +kernel

theorem cert_510 : checkPureCCert dprog_510 cprog_510 cf_510 eqR_510 eqI_510 lbl_510 = true := by
  decide +kernel

end PureCerts633
