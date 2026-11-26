import PureTangleKempe
import FastTangleData633

/-! # PureCerts33 (12 configs, unified `SingleRuleK3.K3Prog` + Kempe, zero-snapshot) -/

namespace PureCerts633
open PureTangleKempe FastTangleData633

set_option maxRecDepth 2000000
set_option maxHeartbeats 0

theorem cert_102 : checkPureCCert dprog_102 cprog_102 cf_102 eqR_102 eqI_102 lbl_102 = true := by
  decide +kernel

theorem cert_179 : checkPureCCert dprog_179 cprog_179 cf_179 eqR_179 eqI_179 lbl_179 = true := by
  decide +kernel

theorem cert_186 : checkPureCCert dprog_186 cprog_186 cf_186 eqR_186 eqI_186 lbl_186 = true := by
  decide +kernel

theorem cert_187 : checkPureCCert dprog_187 cprog_187 cf_187 eqR_187 eqI_187 lbl_187 = true := by
  decide +kernel

theorem cert_213 : checkPureCCert dprog_213 cprog_213 cf_213 eqR_213 eqI_213 lbl_213 = true := by
  decide +kernel

theorem cert_251 : checkPureCCert dprog_251 cprog_251 cf_251 eqR_251 eqI_251 lbl_251 = true := by
  decide +kernel

theorem cert_383 : checkPureDCert dprog_383 cf_383 = true := by
  decide +kernel

theorem cert_456 : checkPureCCert dprog_456 cprog_456 cf_456 eqR_456 eqI_456 lbl_456 = true := by
  decide +kernel

theorem cert_471 : checkPureDCert dprog_471 cf_471 = true := by
  decide +kernel

theorem cert_478 : checkPureCCert dprog_478 cprog_478 cf_478 eqR_478 eqI_478 lbl_478 = true := by
  decide +kernel

theorem cert_539 : checkPureCCert dprog_539 cprog_539 cf_539 eqR_539 eqI_539 lbl_539 = true := by
  decide +kernel

theorem cert_607 : checkPureDCert dprog_607 cf_607 = true := by
  decide +kernel

end PureCerts633
