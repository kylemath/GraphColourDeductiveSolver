import PureTangleKempe
import FastTangleData633

/-! # PureCerts02 (17 configs, unified `SingleRuleK3.K3Prog` + Kempe, zero-snapshot) -/

namespace PureCerts633
open PureTangleKempe FastTangleData633

set_option maxRecDepth 2000000
set_option maxHeartbeats 0

theorem cert_25 : checkPureCCert cf_25 eqR_25 eqI_25 lbl_25 = true := by
  decide +kernel

theorem cert_32 : checkPureDCert cf_32 = true := by
  decide +kernel

theorem cert_43 : checkPureDCert cf_43 = true := by
  decide +kernel

theorem cert_45 : checkPureDCert cf_45 = true := by
  decide +kernel

theorem cert_55 : checkPureCCert cf_55 eqR_55 eqI_55 lbl_55 = true := by
  decide +kernel

theorem cert_84 : checkPureDCert cf_84 = true := by
  decide +kernel

theorem cert_152 : checkPureCCert cf_152 eqR_152 eqI_152 lbl_152 = true := by
  decide +kernel

theorem cert_370 : checkPureCCert cf_370 eqR_370 eqI_370 lbl_370 = true := by
  decide +kernel

theorem cert_374 : checkPureDCert cf_374 = true := by
  decide +kernel

theorem cert_402 : checkPureCCert cf_402 eqR_402 eqI_402 lbl_402 = true := by
  decide +kernel

theorem cert_406 : checkPureDCert cf_406 = true := by
  decide +kernel

theorem cert_412 : checkPureCCert cf_412 eqR_412 eqI_412 lbl_412 = true := by
  decide +kernel

theorem cert_419 : checkPureDCert cf_419 = true := by
  decide +kernel

theorem cert_422 : checkPureDCert cf_422 = true := by
  decide +kernel

theorem cert_426 : checkPureCCert cf_426 eqR_426 eqI_426 lbl_426 = true := by
  decide +kernel

theorem cert_573 : checkPureDCert cf_573 = true := by
  decide +kernel

theorem cert_574 : checkPureCCert cf_574 eqR_574 eqI_574 lbl_574 = true := by
  decide +kernel

end PureCerts633
