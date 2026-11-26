import PureTangleKempe
import FastTangleData633

/-! # PureCerts21 (12 configs, unified `SingleRuleK3.K3Prog` + Kempe, zero-snapshot) -/

namespace PureCerts633
open PureTangleKempe FastTangleData633

set_option maxRecDepth 2000000
set_option maxHeartbeats 0

theorem cert_86 : checkPureDCert dprog_86 cf_86 = true := by
  decide +kernel

theorem cert_90 : checkPureDCert dprog_90 cf_90 = true := by
  decide +kernel

theorem cert_94 : checkPureCCert dprog_94 cprog_94 cf_94 eqR_94 eqI_94 lbl_94 = true := by
  decide +kernel

theorem cert_181 : checkPureCCert dprog_181 cprog_181 cf_181 eqR_181 eqI_181 lbl_181 = true := by
  decide +kernel

theorem cert_395 : checkPureDCert dprog_395 cf_395 = true := by
  decide +kernel

theorem cert_440 : checkPureCCert dprog_440 cprog_440 cf_440 eqR_440 eqI_440 lbl_440 = true := by
  decide +kernel

theorem cert_444 : checkPureCCert dprog_444 cprog_444 cf_444 eqR_444 eqI_444 lbl_444 = true := by
  decide +kernel

theorem cert_474 : checkPureCCert dprog_474 cprog_474 cf_474 eqR_474 eqI_474 lbl_474 = true := by
  decide +kernel

theorem cert_523 : checkPureCCert dprog_523 cprog_523 cf_523 eqR_523 eqI_523 lbl_523 = true := by
  decide +kernel

theorem cert_583 : checkPureCCert dprog_583 cprog_583 cf_583 eqR_583 eqI_583 lbl_583 = true := by
  decide +kernel

theorem cert_585 : checkPureCCert dprog_585 cprog_585 cf_585 eqR_585 eqI_585 lbl_585 = true := by
  decide +kernel

theorem cert_611 : checkPureDCert dprog_611 cf_611 = true := by
  decide +kernel

end PureCerts633
