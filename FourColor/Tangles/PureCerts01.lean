import PureTangleKempe
import FastTangleData633

/-! # PureCerts01 (17 configs, unified `SingleRuleK3.K3Prog` + Kempe, zero-snapshot) -/

namespace PureCerts633
open PureTangleKempe FastTangleData633

set_option maxRecDepth 2000000
set_option maxHeartbeats 0

theorem cert_6 : checkPureDCert dprog_6 cf_6 = true := by
  decide +kernel

theorem cert_15 : checkPureDCert dprog_15 cf_15 = true := by
  decide +kernel

theorem cert_28 : checkPureCCert dprog_28 cprog_28 cf_28 eqR_28 eqI_28 lbl_28 = true := by
  decide +kernel

theorem cert_30 : checkPureDCert dprog_30 cf_30 = true := by
  decide +kernel

theorem cert_52 : checkPureDCert dprog_52 cf_52 = true := by
  decide +kernel

theorem cert_64 : checkPureDCert dprog_64 cf_64 = true := by
  decide +kernel

theorem cert_131 : checkPureCCert dprog_131 cprog_131 cf_131 eqR_131 eqI_131 lbl_131 = true := by
  decide +kernel

theorem cert_143 : checkPureCCert dprog_143 cprog_143 cf_143 eqR_143 eqI_143 lbl_143 = true := by
  decide +kernel

theorem cert_145 : checkPureCCert dprog_145 cprog_145 cf_145 eqR_145 eqI_145 lbl_145 = true := by
  decide +kernel

theorem cert_176 : checkPureDCert dprog_176 cf_176 = true := by
  decide +kernel

theorem cert_250 : checkPureCCert dprog_250 cprog_250 cf_250 eqR_250 eqI_250 lbl_250 = true := by
  decide +kernel

theorem cert_339 : checkPureCCert dprog_339 cprog_339 cf_339 eqR_339 eqI_339 lbl_339 = true := by
  decide +kernel

theorem cert_369 : checkPureDCert dprog_369 cf_369 = true := by
  decide +kernel

theorem cert_404 : checkPureDCert dprog_404 cf_404 = true := by
  decide +kernel

theorem cert_405 : checkPureDCert dprog_405 cf_405 = true := by
  decide +kernel

theorem cert_417 : checkPureDCert dprog_417 cf_417 = true := by
  decide +kernel

theorem cert_450 : checkPureDCert dprog_450 cf_450 = true := by
  decide +kernel

end PureCerts633
