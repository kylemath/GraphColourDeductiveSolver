import PureTangleKempe
import FastTangleData633

/-! # PureCerts08 (17 configs, unified `SingleRuleK3.K3Prog` + Kempe, zero-snapshot) -/

namespace PureCerts633
open PureTangleKempe FastTangleData633

set_option maxRecDepth 2000000
set_option maxHeartbeats 0

theorem cert_4 : checkPureDCert cf_4 = true := by
  decide +kernel

theorem cert_17 : checkPureDCert cf_17 = true := by
  decide +kernel

theorem cert_27 : checkPureDCert cf_27 = true := by
  decide +kernel

theorem cert_62 : checkPureCCert cf_62 eqR_62 eqI_62 lbl_62 = true := by
  decide +kernel

theorem cert_66 : checkPureDCert cf_66 = true := by
  decide +kernel

theorem cert_96 : checkPureDCert cf_96 = true := by
  decide +kernel

theorem cert_108 : checkPureDCert cf_108 = true := by
  decide +kernel

theorem cert_142 : checkPureCCert cf_142 eqR_142 eqI_142 lbl_142 = true := by
  decide +kernel

theorem cert_249 : checkPureCCert cf_249 eqR_249 eqI_249 lbl_249 = true := by
  decide +kernel

theorem cert_328 : checkPureDCert cf_328 = true := by
  decide +kernel

theorem cert_329 : checkPureCCert cf_329 eqR_329 eqI_329 lbl_329 = true := by
  decide +kernel

theorem cert_362 : checkPureDCert cf_362 = true := by
  decide +kernel

theorem cert_368 : checkPureCCert cf_368 eqR_368 eqI_368 lbl_368 = true := by
  decide +kernel

theorem cert_388 : checkPureDCert cf_388 = true := by
  decide +kernel

theorem cert_415 : checkPureDCert cf_415 = true := by
  decide +kernel

theorem cert_427 : checkPureCCert cf_427 eqR_427 eqI_427 lbl_427 = true := by
  decide +kernel

theorem cert_570 : checkPureDCert cf_570 = true := by
  decide +kernel

end PureCerts633
