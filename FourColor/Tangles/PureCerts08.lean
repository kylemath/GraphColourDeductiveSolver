import PureTangleKempe
import FastTangleData633

/-! # PureCerts08 (17 configs, unified `SingleRuleK3.K3Prog` + Kempe, zero-snapshot) -/

namespace PureCerts633
open PureTangleKempe FastTangleData633

set_option maxRecDepth 2000000
set_option maxHeartbeats 0

theorem cert_4 : checkPureDCert dprog_4 cf_4 = true := by
  decide +kernel

theorem cert_17 : checkPureDCert dprog_17 cf_17 = true := by
  decide +kernel

theorem cert_27 : checkPureDCert dprog_27 cf_27 = true := by
  decide +kernel

theorem cert_62 : checkPureCCert dprog_62 cprog_62 cf_62 eqR_62 eqI_62 lbl_62 = true := by
  decide +kernel

theorem cert_66 : checkPureDCert dprog_66 cf_66 = true := by
  decide +kernel

theorem cert_96 : checkPureDCert dprog_96 cf_96 = true := by
  decide +kernel

theorem cert_108 : checkPureDCert dprog_108 cf_108 = true := by
  decide +kernel

theorem cert_142 : checkPureCCert dprog_142 cprog_142 cf_142 eqR_142 eqI_142 lbl_142 = true := by
  decide +kernel

theorem cert_249 : checkPureCCert dprog_249 cprog_249 cf_249 eqR_249 eqI_249 lbl_249 = true := by
  decide +kernel

theorem cert_328 : checkPureDCert dprog_328 cf_328 = true := by
  decide +kernel

theorem cert_329 : checkPureCCert dprog_329 cprog_329 cf_329 eqR_329 eqI_329 lbl_329 = true := by
  decide +kernel

theorem cert_362 : checkPureDCert dprog_362 cf_362 = true := by
  decide +kernel

theorem cert_368 : checkPureCCert dprog_368 cprog_368 cf_368 eqR_368 eqI_368 lbl_368 = true := by
  decide +kernel

theorem cert_388 : checkPureDCert dprog_388 cf_388 = true := by
  decide +kernel

theorem cert_415 : checkPureDCert dprog_415 cf_415 = true := by
  decide +kernel

theorem cert_427 : checkPureCCert dprog_427 cprog_427 cf_427 eqR_427 eqI_427 lbl_427 = true := by
  decide +kernel

theorem cert_570 : checkPureDCert dprog_570 cf_570 = true := by
  decide +kernel

end PureCerts633
