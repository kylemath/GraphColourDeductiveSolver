import PureTangleKempe
import FastTangleData633

/-! # PureCerts11 (17 configs, unified `SingleRuleK3.K3Prog` + Kempe, zero-snapshot) -/

namespace PureCerts633
open PureTangleKempe FastTangleData633

set_option maxRecDepth 2000000
set_option maxHeartbeats 0

theorem cert_3 : checkPureCCert cf_3 eqR_3 eqI_3 lbl_3 = true := by
  decide +kernel

theorem cert_38 : checkPureCCert cf_38 eqR_38 eqI_38 lbl_38 = true := by
  decide +kernel

theorem cert_41 : checkPureCCert cf_41 eqR_41 eqI_41 lbl_41 = true := by
  decide +kernel

theorem cert_54 : checkPureCCert cf_54 eqR_54 eqI_54 lbl_54 = true := by
  decide +kernel

theorem cert_92 : checkPureDCert cf_92 = true := by
  decide +kernel

theorem cert_97 : checkPureDCert cf_97 = true := by
  decide +kernel

theorem cert_122 : checkPureCCert cf_122 eqR_122 eqI_122 lbl_122 = true := by
  decide +kernel

theorem cert_129 : checkPureDCert cf_129 = true := by
  decide +kernel

theorem cert_138 : checkPureCCert cf_138 eqR_138 eqI_138 lbl_138 = true := by
  decide +kernel

theorem cert_149 : checkPureDCert cf_149 = true := by
  decide +kernel

theorem cert_155 : checkPureDCert cf_155 = true := by
  decide +kernel

theorem cert_325 : checkPureDCert cf_325 = true := by
  decide +kernel

theorem cert_327 : checkPureCCert cf_327 eqR_327 eqI_327 lbl_327 = true := by
  decide +kernel

theorem cert_364 : checkPureCCert cf_364 eqR_364 eqI_364 lbl_364 = true := by
  decide +kernel

theorem cert_413 : checkPureDCert cf_413 = true := by
  decide +kernel

theorem cert_428 : checkPureDCert cf_428 = true := by
  decide +kernel

theorem cert_522 : checkPureDCert cf_522 = true := by
  decide +kernel

end PureCerts633
