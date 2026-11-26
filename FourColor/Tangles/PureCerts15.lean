import PureTangleKempe
import FastTangleData633

/-! # PureCerts15 (16 configs, unified `SingleRuleK3.K3Prog` + Kempe, zero-snapshot) -/

namespace PureCerts633
open PureTangleKempe FastTangleData633

set_option maxRecDepth 2000000
set_option maxHeartbeats 0

theorem cert_5 : checkPureDCert dprog_5 cf_5 = true := by
  decide +kernel

theorem cert_113 : checkPureCCert dprog_113 cprog_113 cf_113 eqR_113 eqI_113 lbl_113 = true := by
  decide +kernel

theorem cert_128 : checkPureCCert dprog_128 cprog_128 cf_128 eqR_128 eqI_128 lbl_128 = true := by
  decide +kernel

theorem cert_133 : checkPureDCert dprog_133 cf_133 = true := by
  decide +kernel

theorem cert_334 : checkPureDCert dprog_334 cf_334 = true := by
  decide +kernel

theorem cert_351 : checkPureDCert dprog_351 cf_351 = true := by
  decide +kernel

theorem cert_411 : checkPureCCert dprog_411 cprog_411 cf_411 eqR_411 eqI_411 lbl_411 = true := by
  decide +kernel

theorem cert_420 : checkPureDCert dprog_420 cf_420 = true := by
  decide +kernel

theorem cert_429 : checkPureCCert dprog_429 cprog_429 cf_429 eqR_429 eqI_429 lbl_429 = true := by
  decide +kernel

theorem cert_442 : checkPureCCert dprog_442 cprog_442 cf_442 eqR_442 eqI_442 lbl_442 = true := by
  decide +kernel

theorem cert_462 : checkPureCCert dprog_462 cprog_462 cf_462 eqR_462 eqI_462 lbl_462 = true := by
  decide +kernel

theorem cert_484 : checkPureDCert dprog_484 cf_484 = true := by
  decide +kernel

theorem cert_507 : checkPureCCert dprog_507 cprog_507 cf_507 eqR_507 eqI_507 lbl_507 = true := by
  decide +kernel

theorem cert_568 : checkPureDCert dprog_568 cf_568 = true := by
  decide +kernel

theorem cert_580 : checkPureDCert dprog_580 cf_580 = true := by
  decide +kernel

theorem cert_582 : checkPureDCert dprog_582 cf_582 = true := by
  decide +kernel

end PureCerts633
