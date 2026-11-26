import PureTangleKempe
import FastTangleData633

/-! # PureCerts63 (4 configs, unified `SingleRuleK3.K3Prog` + Kempe, zero-snapshot) -/

namespace PureCerts633
open PureTangleKempe FastTangleData633

set_option maxRecDepth 2000000
set_option maxHeartbeats 0

theorem cert_283 : checkPureCCert dprog_283 cprog_283 cf_283 eqR_283 eqI_283 lbl_283 = true := by
  decide +kernel

theorem cert_297 : checkPureCCert dprog_297 cprog_297 cf_297 eqR_297 eqI_297 lbl_297 = true := by
  decide +kernel

theorem cert_541 : checkPureCCert dprog_541 cprog_541 cf_541 eqR_541 eqI_541 lbl_541 = true := by
  decide +kernel

theorem cert_619 : checkPureCCert dprog_619 cprog_619 cf_619 eqR_619 eqI_619 lbl_619 = true := by
  decide +kernel

end PureCerts633
