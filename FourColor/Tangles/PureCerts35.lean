import PureTangleKempe
import FastTangleData633

/-! # PureCerts35 (1 configs, unified `SingleRuleK3.K3Prog` + Kempe, zero-snapshot) -/

namespace PureCerts633
open PureTangleKempe FastTangleData633

set_option maxRecDepth 2000000
set_option maxHeartbeats 0

theorem cert_612 : checkPureCCert dprog_612 cprog_612 cf_612 eqR_612 eqI_612 lbl_612 = true := by
  decide +kernel

end PureCerts633
