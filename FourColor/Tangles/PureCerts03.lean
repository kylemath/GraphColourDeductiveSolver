import PureTangleKempe
import FastTangleData633

/-! # PureCerts03 (17 configs, unified `SingleRuleK3.K3Prog` + Kempe, zero-snapshot) -/

namespace PureCerts633
open PureTangleKempe FastTangleData633

set_option maxRecDepth 2000000
set_option maxHeartbeats 0

theorem cert_12 : checkPureDCert cf_12 = true := by
  decide +kernel

theorem cert_21 : checkPureDCert cf_21 = true := by
  decide +kernel

theorem cert_33 : checkPureCCert cf_33 eqR_33 eqI_33 lbl_33 = true := by
  decide +kernel

theorem cert_37 : checkPureDCert cf_37 = true := by
  decide +kernel

theorem cert_51 : checkPureCCert cf_51 eqR_51 eqI_51 lbl_51 = true := by
  decide +kernel

theorem cert_80 : checkPureDCert cf_80 = true := by
  decide +kernel

theorem cert_99 : checkPureDCert cf_99 = true := by
  decide +kernel

theorem cert_120 : checkPureDCert cf_120 = true := by
  decide +kernel

theorem cert_147 : checkPureCCert cf_147 eqR_147 eqI_147 lbl_147 = true := by
  decide +kernel

theorem cert_158 : checkPureCCert cf_158 eqR_158 eqI_158 lbl_158 = true := by
  decide +kernel

theorem cert_174 : checkPureDCert cf_174 = true := by
  decide +kernel

theorem cert_245 : checkPureCCert cf_245 eqR_245 eqI_245 lbl_245 = true := by
  decide +kernel

theorem cert_332 : checkPureDCert cf_332 = true := by
  decide +kernel

theorem cert_338 : checkPureCCert cf_338 eqR_338 eqI_338 lbl_338 = true := by
  decide +kernel

theorem cert_344 : checkPureCCert cf_344 eqR_344 eqI_344 lbl_344 = true := by
  decide +kernel

theorem cert_360 : checkPureDCert cf_360 = true := by
  decide +kernel

theorem cert_386 : checkPureDCert cf_386 = true := by
  decide +kernel

end PureCerts633
