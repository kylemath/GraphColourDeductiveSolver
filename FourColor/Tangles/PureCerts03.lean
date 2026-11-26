import PureTangleKempe
import FastTangleData633

/-! # PureCerts03 (17 configs, unified `SingleRuleK3.K3Prog` + Kempe, zero-snapshot) -/

namespace PureCerts633
open PureTangleKempe FastTangleData633

set_option maxRecDepth 2000000
set_option maxHeartbeats 0

theorem cert_12 : checkPureDCert dprog_12 cf_12 = true := by
  decide +kernel

theorem cert_21 : checkPureDCert dprog_21 cf_21 = true := by
  decide +kernel

theorem cert_33 : checkPureCCert dprog_33 cprog_33 cf_33 eqR_33 eqI_33 lbl_33 = true := by
  decide +kernel

theorem cert_37 : checkPureDCert dprog_37 cf_37 = true := by
  decide +kernel

theorem cert_51 : checkPureCCert dprog_51 cprog_51 cf_51 eqR_51 eqI_51 lbl_51 = true := by
  decide +kernel

theorem cert_80 : checkPureDCert dprog_80 cf_80 = true := by
  decide +kernel

theorem cert_99 : checkPureDCert dprog_99 cf_99 = true := by
  decide +kernel

theorem cert_120 : checkPureDCert dprog_120 cf_120 = true := by
  decide +kernel

theorem cert_147 : checkPureCCert dprog_147 cprog_147 cf_147 eqR_147 eqI_147 lbl_147 = true := by
  decide +kernel

theorem cert_158 : checkPureCCert dprog_158 cprog_158 cf_158 eqR_158 eqI_158 lbl_158 = true := by
  decide +kernel

theorem cert_174 : checkPureDCert dprog_174 cf_174 = true := by
  decide +kernel

theorem cert_245 : checkPureCCert dprog_245 cprog_245 cf_245 eqR_245 eqI_245 lbl_245 = true := by
  decide +kernel

theorem cert_332 : checkPureDCert dprog_332 cf_332 = true := by
  decide +kernel

theorem cert_338 : checkPureCCert dprog_338 cprog_338 cf_338 eqR_338 eqI_338 lbl_338 = true := by
  decide +kernel

theorem cert_344 : checkPureCCert dprog_344 cprog_344 cf_344 eqR_344 eqI_344 lbl_344 = true := by
  decide +kernel

theorem cert_360 : checkPureDCert dprog_360 cf_360 = true := by
  decide +kernel

theorem cert_386 : checkPureDCert dprog_386 cf_386 = true := by
  decide +kernel

end PureCerts633
