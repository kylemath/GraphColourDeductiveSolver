import PureTangleKempe
import FastTangleData633

/-! # PureCerts60 (3 configs, unified `SingleRuleK3.K3Prog` + Kempe, zero-snapshot) -/

namespace PureCerts633
open PureTangleKempe FastTangleData633

set_option maxRecDepth 2000000
set_option maxHeartbeats 0

theorem cert_280 : checkPureCCert cf_280 eqR_280 eqI_280 lbl_280 = true := by
  decide +kernel

theorem cert_308 : checkPureCCert cf_308 eqR_308 eqI_308 lbl_308 = true := by
  decide +kernel

theorem cert_496 : checkPureCCert cf_496 eqR_496 eqI_496 lbl_496 = true := by
  decide +kernel

end PureCerts633
