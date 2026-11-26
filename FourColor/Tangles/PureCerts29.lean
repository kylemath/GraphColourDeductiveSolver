import PureTangleKempe
import FastTangleData633

/-! # PureCerts29 (12 configs, unified `SingleRuleK3.K3Prog` + Kempe, zero-snapshot) -/

namespace PureCerts633
open PureTangleKempe FastTangleData633

set_option maxRecDepth 2000000
set_option maxHeartbeats 0

theorem cert_95 : checkPureCCert dprog_95 cprog_95 cf_95 eqR_95 eqI_95 lbl_95 = true := by
  decide +kernel

theorem cert_105 : checkPureDCert dprog_105 cf_105 = true := by
  decide +kernel

theorem cert_184 : checkPureCCert dprog_184 cprog_184 cf_184 eqR_184 eqI_184 lbl_184 = true := by
  decide +kernel

theorem cert_185 : checkPureCCert dprog_185 cprog_185 cf_185 eqR_185 eqI_185 lbl_185 = true := by
  decide +kernel

theorem cert_196 : checkPureCCert dprog_196 cprog_196 cf_196 eqR_196 eqI_196 lbl_196 = true := by
  decide +kernel

theorem cert_198 : checkPureCCert dprog_198 cprog_198 cf_198 eqR_198 eqI_198 lbl_198 = true := by
  decide +kernel

theorem cert_210 : checkPureDCert dprog_210 cf_210 = true := by
  decide +kernel

theorem cert_379 : checkPureCCert dprog_379 cprog_379 cf_379 eqR_379 eqI_379 lbl_379 = true := by
  decide +kernel

theorem cert_453 : checkPureCCert dprog_453 cprog_453 cf_453 eqR_453 eqI_453 lbl_453 = true := by
  decide +kernel

theorem cert_455 : checkPureCCert dprog_455 cprog_455 cf_455 eqR_455 eqI_455 lbl_455 = true := by
  decide +kernel

theorem cert_513 : checkPureDCert dprog_513 cf_513 = true := by
  decide +kernel

theorem cert_526 : checkPureDCert dprog_526 cf_526 = true := by
  decide +kernel

end PureCerts633
