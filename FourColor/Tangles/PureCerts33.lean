import PureTangleKempe
import FastTangleData633

/-! # PureCerts33 (12 configs, unified `SingleRuleK3.K3Prog` + Kempe, zero-snapshot) -/

namespace PureCerts633
open PureTangleKempe FastTangleData633

set_option maxRecDepth 2000000
set_option maxHeartbeats 0

theorem cert_102 : checkPureCCert cf_102 eqR_102 eqI_102 lbl_102 = true := by
  decide +kernel

theorem cert_179 : checkPureCCert cf_179 eqR_179 eqI_179 lbl_179 = true := by
  decide +kernel

theorem cert_186 : checkPureCCert cf_186 eqR_186 eqI_186 lbl_186 = true := by
  decide +kernel

theorem cert_187 : checkPureCCert cf_187 eqR_187 eqI_187 lbl_187 = true := by
  decide +kernel

theorem cert_213 : checkPureCCert cf_213 eqR_213 eqI_213 lbl_213 = true := by
  decide +kernel

theorem cert_251 : checkPureCCert cf_251 eqR_251 eqI_251 lbl_251 = true := by
  decide +kernel

theorem cert_383 : checkPureDCert cf_383 = true := by
  decide +kernel

theorem cert_456 : checkPureCCert cf_456 eqR_456 eqI_456 lbl_456 = true := by
  decide +kernel

theorem cert_471 : checkPureDCert cf_471 = true := by
  decide +kernel

theorem cert_478 : checkPureCCert cf_478 eqR_478 eqI_478 lbl_478 = true := by
  decide +kernel

theorem cert_539 : checkPureCCert cf_539 eqR_539 eqI_539 lbl_539 = true := by
  decide +kernel

theorem cert_607 : checkPureDCert cf_607 = true := by
  decide +kernel

end PureCerts633
