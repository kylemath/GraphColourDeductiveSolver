import PureTangleKempe
import FastTangleData633

/-! # PureCerts07 (17 configs, unified `SingleRuleK3.K3Prog` + Kempe, zero-snapshot) -/

namespace PureCerts633
open PureTangleKempe FastTangleData633

set_option maxRecDepth 2000000
set_option maxHeartbeats 0

theorem cert_11 : checkPureDCert dprog_11 cf_11 = true := by
  decide +kernel

theorem cert_29 : checkPureDCert dprog_29 cf_29 = true := by
  decide +kernel

theorem cert_31 : checkPureCCert dprog_31 cprog_31 cf_31 eqR_31 eqI_31 lbl_31 = true := by
  decide +kernel

theorem cert_50 : checkPureDCert dprog_50 cf_50 = true := by
  decide +kernel

theorem cert_63 : checkPureCCert dprog_63 cprog_63 cf_63 eqR_63 eqI_63 lbl_63 = true := by
  decide +kernel

theorem cert_134 : checkPureCCert dprog_134 cprog_134 cf_134 eqR_134 eqI_134 lbl_134 = true := by
  decide +kernel

theorem cert_139 : checkPureCCert dprog_139 cprog_139 cf_139 eqR_139 eqI_139 lbl_139 = true := by
  decide +kernel

theorem cert_153 : checkPureDCert dprog_153 cf_153 = true := by
  decide +kernel

theorem cert_246 : checkPureDCert dprog_246 cf_246 = true := by
  decide +kernel

theorem cert_341 : checkPureCCert dprog_341 cprog_341 cf_341 eqR_341 eqI_341 lbl_341 = true := by
  decide +kernel

theorem cert_349 : checkPureDCert dprog_349 cf_349 = true := by
  decide +kernel

theorem cert_358 : checkPureCCert dprog_358 cprog_358 cf_358 eqR_358 eqI_358 lbl_358 = true := by
  decide +kernel

theorem cert_390 : checkPureDCert dprog_390 cf_390 = true := by
  decide +kernel

theorem cert_572 : checkPureDCert dprog_572 cf_572 = true := by
  decide +kernel

theorem cert_581 : checkPureCCert dprog_581 cprog_581 cf_581 eqR_581 eqI_581 lbl_581 = true := by
  decide +kernel

theorem cert_591 : checkPureCCert dprog_591 cprog_591 cf_591 eqR_591 eqI_591 lbl_591 = true := by
  decide +kernel

theorem cert_623 : checkPureDCert dprog_623 cf_623 = true := by
  decide +kernel

end PureCerts633
