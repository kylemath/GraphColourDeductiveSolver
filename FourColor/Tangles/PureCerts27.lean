import PureTangleKempe
import FastTangleData633

/-! # PureCerts27 (12 configs, unified `SingleRuleK3.K3Prog` + Kempe, zero-snapshot) -/

namespace PureCerts633
open PureTangleKempe FastTangleData633

set_option maxRecDepth 2000000
set_option maxHeartbeats 0

theorem cert_170 : checkPureDCert dprog_170 cf_170 = true := by
  decide +kernel

theorem cert_190 : checkPureDCert dprog_190 cf_190 = true := by
  decide +kernel

theorem cert_194 : checkPureCCert dprog_194 cprog_194 cf_194 eqR_194 eqI_194 lbl_194 = true := by
  decide +kernel

theorem cert_197 : checkPureCCert dprog_197 cprog_197 cf_197 eqR_197 eqI_197 lbl_197 = true := by
  decide +kernel

theorem cert_208 : checkPureDCert dprog_208 cf_208 = true := by
  decide +kernel

theorem cert_445 : checkPureCCert dprog_445 cprog_445 cf_445 eqR_445 eqI_445 lbl_445 = true := by
  decide +kernel

theorem cert_472 : checkPureDCert dprog_472 cf_472 = true := by
  decide +kernel

theorem cert_519 : checkPureCCert dprog_519 cprog_519 cf_519 eqR_519 eqI_519 lbl_519 = true := by
  decide +kernel

theorem cert_589 : checkPureDCert dprog_589 cf_589 = true := by
  decide +kernel

theorem cert_594 : checkPureDCert dprog_594 cf_594 = true := by
  decide +kernel

theorem cert_603 : checkPureCCert dprog_603 cprog_603 cf_603 eqR_603 eqI_603 lbl_603 = true := by
  decide +kernel

theorem cert_616 : checkPureCCert dprog_616 cprog_616 cf_616 eqR_616 eqI_616 lbl_616 = true := by
  decide +kernel

end PureCerts633
