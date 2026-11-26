import PureTangleKempe
import FastTangleData633

/-! # PureCerts05 (17 configs, unified `SingleRuleK3.K3Prog` + Kempe, zero-snapshot) -/

namespace PureCerts633
open PureTangleKempe FastTangleData633

set_option maxRecDepth 2000000
set_option maxHeartbeats 0

theorem cert_24 : checkPureDCert dprog_24 cf_24 = true := by
  decide +kernel

theorem cert_34 : checkPureCCert dprog_34 cprog_34 cf_34 eqR_34 eqI_34 lbl_34 = true := by
  decide +kernel

theorem cert_47 : checkPureDCert dprog_47 cf_47 = true := by
  decide +kernel

theorem cert_56 : checkPureDCert dprog_56 cf_56 = true := by
  decide +kernel

theorem cert_58 : checkPureDCert dprog_58 cf_58 = true := by
  decide +kernel

theorem cert_85 : checkPureDCert dprog_85 cf_85 = true := by
  decide +kernel

theorem cert_136 : checkPureCCert dprog_136 cprog_136 cf_136 eqR_136 eqI_136 lbl_136 = true := by
  decide +kernel

theorem cert_257 : checkPureCCert dprog_257 cprog_257 cf_257 eqR_257 eqI_257 lbl_257 = true := by
  decide +kernel

theorem cert_375 : checkPureDCert dprog_375 cf_375 = true := by
  decide +kernel

theorem cert_382 : checkPureDCert dprog_382 cf_382 = true := by
  decide +kernel

theorem cert_414 : checkPureCCert dprog_414 cprog_414 cf_414 eqR_414 eqI_414 lbl_414 = true := by
  decide +kernel

theorem cert_416 : checkPureDCert dprog_416 cf_416 = true := by
  decide +kernel

theorem cert_423 : checkPureDCert dprog_423 cf_423 = true := by
  decide +kernel

theorem cert_430 : checkPureCCert dprog_430 cprog_430 cf_430 eqR_430 eqI_430 lbl_430 = true := by
  decide +kernel

theorem cert_433 : checkPureCCert dprog_433 cprog_433 cf_433 eqR_433 eqI_433 lbl_433 = true := by
  decide +kernel

theorem cert_577 : checkPureDCert dprog_577 cf_577 = true := by
  decide +kernel

theorem cert_621 : checkPureDCert dprog_621 cf_621 = true := by
  decide +kernel

end PureCerts633
