import PureTangleKempe
import FastTangleData633

/-! # PureCerts18 (13 configs, unified `SingleRuleK3.K3Prog` + Kempe, zero-snapshot) -/

namespace PureCerts633
open PureTangleKempe FastTangleData633

set_option maxRecDepth 2000000
set_option maxHeartbeats 0

theorem cert_22 : checkPureCCert dprog_22 cprog_22 cf_22 eqR_22 eqI_22 lbl_22 = true := by
  decide +kernel

theorem cert_100 : checkPureCCert dprog_100 cprog_100 cf_100 eqR_100 eqI_100 lbl_100 = true := by
  decide +kernel

theorem cert_205 : checkPureCCert dprog_205 cprog_205 cf_205 eqR_205 eqI_205 lbl_205 = true := by
  decide +kernel

theorem cert_261 : checkPureCCert dprog_261 cprog_261 cf_261 eqR_261 eqI_261 lbl_261 = true := by
  decide +kernel

theorem cert_274 : checkPureCCert dprog_274 cprog_274 cf_274 eqR_274 eqI_274 lbl_274 = true := by
  decide +kernel

theorem cert_437 : checkPureCCert dprog_437 cprog_437 cf_437 eqR_437 eqI_437 lbl_437 = true := by
  decide +kernel

theorem cert_454 : checkPureCCert dprog_454 cprog_454 cf_454 eqR_454 eqI_454 lbl_454 = true := by
  decide +kernel

theorem cert_476 : checkPureCCert dprog_476 cprog_476 cf_476 eqR_476 eqI_476 lbl_476 = true := by
  decide +kernel

theorem cert_524 : checkPureDCert dprog_524 cf_524 = true := by
  decide +kernel

theorem cert_550 : checkPureCCert dprog_550 cprog_550 cf_550 eqR_550 eqI_550 lbl_550 = true := by
  decide +kernel

theorem cert_601 : checkPureCCert dprog_601 cprog_601 cf_601 eqR_601 eqI_601 lbl_601 = true := by
  decide +kernel

theorem cert_606 : checkPureDCert dprog_606 cf_606 = true := by
  decide +kernel

theorem cert_625 : checkPureCCert dprog_625 cprog_625 cf_625 eqR_625 eqI_625 lbl_625 = true := by
  decide +kernel

end PureCerts633
