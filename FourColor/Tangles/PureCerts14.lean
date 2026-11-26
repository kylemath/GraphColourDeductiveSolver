import PureTangleKempe
import FastTangleData633

/-! # PureCerts14 (16 configs, unified `SingleRuleK3.K3Prog` + Kempe, zero-snapshot) -/

namespace PureCerts633
open PureTangleKempe FastTangleData633

set_option maxRecDepth 2000000
set_option maxHeartbeats 0

theorem cert_60 : checkPureDCert cf_60 = true := by
  decide +kernel

theorem cert_76 : checkPureDCert cf_76 = true := by
  decide +kernel

theorem cert_81 : checkPureDCert cf_81 = true := by
  decide +kernel

theorem cert_126 : checkPureCCert cf_126 eqR_126 eqI_126 lbl_126 = true := by
  decide +kernel

theorem cert_330 : checkPureDCert cf_330 = true := by
  decide +kernel

theorem cert_346 : checkPureCCert cf_346 eqR_346 eqI_346 lbl_346 = true := by
  decide +kernel

theorem cert_367 : checkPureCCert cf_367 eqR_367 eqI_367 lbl_367 = true := by
  decide +kernel

theorem cert_391 : checkPureDCert cf_391 = true := by
  decide +kernel

theorem cert_408 : checkPureDCert cf_408 = true := by
  decide +kernel

theorem cert_409 : checkPureCCert cf_409 eqR_409 eqI_409 lbl_409 = true := by
  decide +kernel

theorem cert_418 : checkPureCCert cf_418 eqR_418 eqI_418 lbl_418 = true := by
  decide +kernel

theorem cert_432 : checkPureCCert cf_432 eqR_432 eqI_432 lbl_432 = true := by
  decide +kernel

theorem cert_451 : checkPureCCert cf_451 eqR_451 eqI_451 lbl_451 = true := by
  decide +kernel

theorem cert_461 : checkPureCCert cf_461 eqR_461 eqI_461 lbl_461 = true := by
  decide +kernel

theorem cert_567 : checkPureDCert cf_567 = true := by
  decide +kernel

theorem cert_579 : checkPureDCert cf_579 = true := by
  decide +kernel

end PureCerts633
