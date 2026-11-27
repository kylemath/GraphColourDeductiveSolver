import PureTangleKempe
import FastTangleData633

/-! # PureCerts21 (12 configs, unified `SingleRuleK3.K3Prog` + Kempe, zero-snapshot) -/

namespace PureCerts633
open PureTangleKempe FastTangleData633

set_option maxRecDepth 2000000
set_option maxHeartbeats 0

theorem cert_86 : checkPureDCert cf_86 = true := by
  decide +kernel

theorem cert_90 : checkPureDCert cf_90 = true := by
  decide +kernel

theorem cert_94 : checkPureCCert cf_94 eqR_94 eqI_94 lbl_94 = true := by
  decide +kernel

theorem cert_181 : checkPureCCert cf_181 eqR_181 eqI_181 lbl_181 = true := by
  decide +kernel

theorem cert_395 : checkPureDCert cf_395 = true := by
  decide +kernel

theorem cert_440 : checkPureCCert cf_440 eqR_440 eqI_440 lbl_440 = true := by
  decide +kernel

theorem cert_444 : checkPureCCert cf_444 eqR_444 eqI_444 lbl_444 = true := by
  decide +kernel

theorem cert_474 : checkPureCCert cf_474 eqR_474 eqI_474 lbl_474 = true := by
  decide +kernel

theorem cert_523 : checkPureCCert cf_523 eqR_523 eqI_523 lbl_523 = true := by
  decide +kernel

theorem cert_583 : checkPureCCert cf_583 eqR_583 eqI_583 lbl_583 = true := by
  decide +kernel

theorem cert_585 : checkPureCCert cf_585 eqR_585 eqI_585 lbl_585 = true := by
  decide +kernel

theorem cert_611 : checkPureDCert cf_611 = true := by
  decide +kernel

end PureCerts633
