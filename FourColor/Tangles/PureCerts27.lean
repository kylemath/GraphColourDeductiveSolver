import PureTangleKempe
import FastTangleData633

/-! # PureCerts27 (12 configs, unified `SingleRuleK3.K3Prog` + Kempe, zero-snapshot) -/

namespace PureCerts633
open PureTangleKempe FastTangleData633

set_option maxRecDepth 2000000
set_option maxHeartbeats 0

theorem cert_170 : checkPureDCert cf_170 = true := by
  decide +kernel

theorem cert_190 : checkPureDCert cf_190 = true := by
  decide +kernel

theorem cert_194 : checkPureCCert cf_194 eqR_194 eqI_194 lbl_194 = true := by
  decide +kernel

theorem cert_197 : checkPureCCert cf_197 eqR_197 eqI_197 lbl_197 = true := by
  decide +kernel

theorem cert_208 : checkPureDCert cf_208 = true := by
  decide +kernel

theorem cert_445 : checkPureCCert cf_445 eqR_445 eqI_445 lbl_445 = true := by
  decide +kernel

theorem cert_472 : checkPureDCert cf_472 = true := by
  decide +kernel

theorem cert_519 : checkPureCCert cf_519 eqR_519 eqI_519 lbl_519 = true := by
  decide +kernel

theorem cert_589 : checkPureDCert cf_589 = true := by
  decide +kernel

theorem cert_594 : checkPureDCert cf_594 = true := by
  decide +kernel

theorem cert_603 : checkPureCCert cf_603 eqR_603 eqI_603 lbl_603 = true := by
  decide +kernel

theorem cert_616 : checkPureCCert cf_616 eqR_616 eqI_616 lbl_616 = true := by
  decide +kernel

end PureCerts633
