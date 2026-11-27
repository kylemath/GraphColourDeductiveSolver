import PureTangleKempe
import FastTangleData633

/-! # PureCerts30 (12 configs, unified `SingleRuleK3.K3Prog` + Kempe, zero-snapshot) -/

namespace PureCerts633
open PureTangleKempe FastTangleData633

set_option maxRecDepth 2000000
set_option maxHeartbeats 0

theorem cert_168 : checkPureCCert cf_168 eqR_168 eqI_168 lbl_168 = true := by
  decide +kernel

theorem cert_171 : checkPureCCert cf_171 eqR_171 eqI_171 lbl_171 = true := by
  decide +kernel

theorem cert_182 : checkPureCCert cf_182 eqR_182 eqI_182 lbl_182 = true := by
  decide +kernel

theorem cert_200 : checkPureCCert cf_200 eqR_200 eqI_200 lbl_200 = true := by
  decide +kernel

theorem cert_248 : checkPureCCert cf_248 eqR_248 eqI_248 lbl_248 = true := by
  decide +kernel

theorem cert_372 : checkPureCCert cf_372 eqR_372 eqI_372 lbl_372 = true := by
  decide +kernel

theorem cert_376 : checkPureCCert cf_376 eqR_376 eqI_376 lbl_376 = true := by
  decide +kernel

theorem cert_380 : checkPureCCert cf_380 eqR_380 eqI_380 lbl_380 = true := by
  decide +kernel

theorem cert_449 : checkPureCCert cf_449 eqR_449 eqI_449 lbl_449 = true := by
  decide +kernel

theorem cert_460 : checkPureCCert cf_460 eqR_460 eqI_460 lbl_460 = true := by
  decide +kernel

theorem cert_514 : checkPureDCert cf_514 = true := by
  decide +kernel

theorem cert_528 : checkPureDCert cf_528 = true := by
  decide +kernel

end PureCerts633
