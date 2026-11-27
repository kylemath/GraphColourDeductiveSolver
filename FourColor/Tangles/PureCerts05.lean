import PureTangleKempe
import FastTangleData633

/-! # PureCerts05 (17 configs, unified `SingleRuleK3.K3Prog` + Kempe, zero-snapshot) -/

namespace PureCerts633
open PureTangleKempe FastTangleData633

set_option maxRecDepth 2000000
set_option maxHeartbeats 0

theorem cert_24 : checkPureDCert cf_24 = true := by
  decide +kernel

theorem cert_34 : checkPureCCert cf_34 eqR_34 eqI_34 lbl_34 = true := by
  decide +kernel

theorem cert_47 : checkPureDCert cf_47 = true := by
  decide +kernel

theorem cert_56 : checkPureDCert cf_56 = true := by
  decide +kernel

theorem cert_58 : checkPureDCert cf_58 = true := by
  decide +kernel

theorem cert_85 : checkPureDCert cf_85 = true := by
  decide +kernel

theorem cert_136 : checkPureCCert cf_136 eqR_136 eqI_136 lbl_136 = true := by
  decide +kernel

theorem cert_257 : checkPureCCert cf_257 eqR_257 eqI_257 lbl_257 = true := by
  decide +kernel

theorem cert_375 : checkPureDCert cf_375 = true := by
  decide +kernel

theorem cert_382 : checkPureDCert cf_382 = true := by
  decide +kernel

theorem cert_414 : checkPureCCert cf_414 eqR_414 eqI_414 lbl_414 = true := by
  decide +kernel

theorem cert_416 : checkPureDCert cf_416 = true := by
  decide +kernel

theorem cert_423 : checkPureDCert cf_423 = true := by
  decide +kernel

theorem cert_430 : checkPureCCert cf_430 eqR_430 eqI_430 lbl_430 = true := by
  decide +kernel

theorem cert_433 : checkPureCCert cf_433 eqR_433 eqI_433 lbl_433 = true := by
  decide +kernel

theorem cert_577 : checkPureDCert cf_577 = true := by
  decide +kernel

theorem cert_621 : checkPureDCert cf_621 = true := by
  decide +kernel

end PureCerts633
