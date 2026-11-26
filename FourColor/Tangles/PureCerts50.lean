import PureTangleKempe
import FastTangleData633

/-! # PureCerts50 (5 configs, unified `SingleRuleK3.K3Prog` + Kempe, zero-snapshot) -/

namespace PureCerts633
open PureTangleKempe FastTangleData633

set_option maxRecDepth 2000000
set_option maxHeartbeats 0

theorem cert_225 : checkPureCCert dprog_225 cprog_225 cf_225 eqR_225 eqI_225 lbl_225 = true := by
  decide +kernel

theorem cert_292 : checkPureCCert dprog_292 cprog_292 cf_292 eqR_292 eqI_292 lbl_292 = true := by
  decide +kernel

theorem cert_293 : checkPureCCert dprog_293 cprog_293 cf_293 eqR_293 eqI_293 lbl_293 = true := by
  decide +kernel

theorem cert_313 : checkPureDCert dprog_313 cf_313 = true := by
  decide +kernel

theorem cert_487 : checkPureCCert dprog_487 cprog_487 cf_487 eqR_487 eqI_487 lbl_487 = true := by
  decide +kernel

end PureCerts633
