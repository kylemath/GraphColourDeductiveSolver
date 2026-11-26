import PureTangleKempe
import FastTangleData633

/-! # PureCerts02 (17 configs, unified `SingleRuleK3.K3Prog` + Kempe, zero-snapshot) -/

namespace PureCerts633
open PureTangleKempe FastTangleData633

set_option maxRecDepth 2000000
set_option maxHeartbeats 0

theorem cert_25 : checkPureCCert dprog_25 cprog_25 cf_25 eqR_25 eqI_25 lbl_25 = true := by
  decide +kernel

theorem cert_32 : checkPureDCert dprog_32 cf_32 = true := by
  decide +kernel

theorem cert_43 : checkPureDCert dprog_43 cf_43 = true := by
  decide +kernel

theorem cert_45 : checkPureDCert dprog_45 cf_45 = true := by
  decide +kernel

theorem cert_55 : checkPureCCert dprog_55 cprog_55 cf_55 eqR_55 eqI_55 lbl_55 = true := by
  decide +kernel

theorem cert_84 : checkPureDCert dprog_84 cf_84 = true := by
  decide +kernel

theorem cert_152 : checkPureCCert dprog_152 cprog_152 cf_152 eqR_152 eqI_152 lbl_152 = true := by
  decide +kernel

theorem cert_370 : checkPureCCert dprog_370 cprog_370 cf_370 eqR_370 eqI_370 lbl_370 = true := by
  decide +kernel

theorem cert_374 : checkPureDCert dprog_374 cf_374 = true := by
  decide +kernel

theorem cert_402 : checkPureCCert dprog_402 cprog_402 cf_402 eqR_402 eqI_402 lbl_402 = true := by
  decide +kernel

theorem cert_406 : checkPureDCert dprog_406 cf_406 = true := by
  decide +kernel

theorem cert_412 : checkPureCCert dprog_412 cprog_412 cf_412 eqR_412 eqI_412 lbl_412 = true := by
  decide +kernel

theorem cert_419 : checkPureDCert dprog_419 cf_419 = true := by
  decide +kernel

theorem cert_422 : checkPureDCert dprog_422 cf_422 = true := by
  decide +kernel

theorem cert_426 : checkPureCCert dprog_426 cprog_426 cf_426 eqR_426 eqI_426 lbl_426 = true := by
  decide +kernel

theorem cert_573 : checkPureDCert dprog_573 cf_573 = true := by
  decide +kernel

theorem cert_574 : checkPureCCert dprog_574 cprog_574 cf_574 eqR_574 eqI_574 lbl_574 = true := by
  decide +kernel

end PureCerts633
