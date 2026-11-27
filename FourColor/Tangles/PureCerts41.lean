import PureTangleKempe
import FastTangleData633

/-! # PureCerts41 (4 configs, unified `SingleRuleK3.K3Prog` + Kempe, zero-snapshot) -/

namespace PureCerts633
open PureTangleKempe FastTangleData633

set_option maxRecDepth 2000000
set_option maxHeartbeats 0

theorem cert_218 : checkPureCCert cf_218 eqR_218 eqI_218 lbl_218 = true := by
  decide +kernel

theorem cert_500 : checkPureCCert cf_500 eqR_500 eqI_500 lbl_500 = true := by
  decide +kernel

theorem cert_540 : checkPureCCert cf_540 eqR_540 eqI_540 lbl_540 = true := by
  decide +kernel

theorem cert_547 : checkPureDCert cf_547 = true := by
  decide +kernel

end PureCerts633
