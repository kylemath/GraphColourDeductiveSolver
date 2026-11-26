import PureTangleKempe
import FastTangleData633

/-! # PureCerts11 (17 configs, unified `SingleRuleK3.K3Prog` + Kempe, zero-snapshot) -/

namespace PureCerts633
open PureTangleKempe FastTangleData633

set_option maxRecDepth 2000000
set_option maxHeartbeats 0

theorem cert_3 : checkPureCCert dprog_3 cprog_3 cf_3 eqR_3 eqI_3 lbl_3 = true := by
  decide +kernel

theorem cert_38 : checkPureCCert dprog_38 cprog_38 cf_38 eqR_38 eqI_38 lbl_38 = true := by
  decide +kernel

theorem cert_41 : checkPureCCert dprog_41 cprog_41 cf_41 eqR_41 eqI_41 lbl_41 = true := by
  decide +kernel

theorem cert_54 : checkPureCCert dprog_54 cprog_54 cf_54 eqR_54 eqI_54 lbl_54 = true := by
  decide +kernel

theorem cert_92 : checkPureDCert dprog_92 cf_92 = true := by
  decide +kernel

theorem cert_97 : checkPureDCert dprog_97 cf_97 = true := by
  decide +kernel

theorem cert_122 : checkPureCCert dprog_122 cprog_122 cf_122 eqR_122 eqI_122 lbl_122 = true := by
  decide +kernel

theorem cert_129 : checkPureDCert dprog_129 cf_129 = true := by
  decide +kernel

theorem cert_138 : checkPureCCert dprog_138 cprog_138 cf_138 eqR_138 eqI_138 lbl_138 = true := by
  decide +kernel

theorem cert_149 : checkPureDCert dprog_149 cf_149 = true := by
  decide +kernel

theorem cert_155 : checkPureDCert dprog_155 cf_155 = true := by
  decide +kernel

theorem cert_325 : checkPureDCert dprog_325 cf_325 = true := by
  decide +kernel

theorem cert_327 : checkPureCCert dprog_327 cprog_327 cf_327 eqR_327 eqI_327 lbl_327 = true := by
  decide +kernel

theorem cert_364 : checkPureCCert dprog_364 cprog_364 cf_364 eqR_364 eqI_364 lbl_364 = true := by
  decide +kernel

theorem cert_413 : checkPureDCert dprog_413 cf_413 = true := by
  decide +kernel

theorem cert_428 : checkPureDCert dprog_428 cf_428 = true := by
  decide +kernel

theorem cert_522 : checkPureDCert dprog_522 cf_522 = true := by
  decide +kernel

end PureCerts633
