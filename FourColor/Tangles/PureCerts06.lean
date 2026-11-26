import PureTangleKempe
import FastTangleData633

/-! # PureCerts06 (17 configs, unified `SingleRuleK3.K3Prog` + Kempe, zero-snapshot) -/

namespace PureCerts633
open PureTangleKempe FastTangleData633

set_option maxRecDepth 2000000
set_option maxHeartbeats 0

theorem cert_0 : checkPureDCert dprog_0 cf_0 = true := by
  decide +kernel

theorem cert_18 : checkPureDCert dprog_18 cf_18 = true := by
  decide +kernel

theorem cert_39 : checkPureCCert dprog_39 cprog_39 cf_39 eqR_39 eqI_39 lbl_39 = true := by
  decide +kernel

theorem cert_40 : checkPureDCert dprog_40 cf_40 = true := by
  decide +kernel

theorem cert_98 : checkPureDCert dprog_98 cf_98 = true := by
  decide +kernel

theorem cert_104 : checkPureDCert dprog_104 cf_104 = true := by
  decide +kernel

theorem cert_118 : checkPureCCert dprog_118 cprog_118 cf_118 eqR_118 eqI_118 lbl_118 = true := by
  decide +kernel

theorem cert_150 : checkPureDCert dprog_150 cf_150 = true := by
  decide +kernel

theorem cert_157 : checkPureDCert dprog_157 cf_157 = true := by
  decide +kernel

theorem cert_172 : checkPureDCert dprog_172 cf_172 = true := by
  decide +kernel

theorem cert_354 : checkPureDCert dprog_354 cf_354 = true := by
  decide +kernel

theorem cert_365 : checkPureCCert dprog_365 cprog_365 cf_365 eqR_365 eqI_365 lbl_365 = true := by
  decide +kernel

theorem cert_392 : checkPureDCert dprog_392 cf_392 = true := by
  decide +kernel

theorem cert_410 : checkPureCCert dprog_410 cprog_410 cf_410 eqR_410 eqI_410 lbl_410 = true := by
  decide +kernel

theorem cert_421 : checkPureDCert dprog_421 cf_421 = true := by
  decide +kernel

theorem cert_452 : checkPureDCert dprog_452 cf_452 = true := by
  decide +kernel

theorem cert_559 : checkPureDCert dprog_559 cf_559 = true := by
  decide +kernel

end PureCerts633
