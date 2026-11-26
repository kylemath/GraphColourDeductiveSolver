import PureTangleKempe
import FastTangleData633

/-! # PureCerts44 (1 configs, unified `SingleRuleK3.K3Prog` + Kempe, zero-snapshot) -/

namespace PureCerts633
open PureTangleKempe FastTangleData633

set_option maxRecDepth 2000000
set_option maxHeartbeats 0

theorem cert_561 : checkPureCCert dprog_561 cprog_561 cf_561 eqR_561 eqI_561 lbl_561 = true := by
  decide +kernel

end PureCerts633
