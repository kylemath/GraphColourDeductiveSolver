import PureTangleKempe
import FastTangleData633

/-! # PureCerts50 (5 configs, unified `SingleRuleK3.K3Prog` + Kempe, zero-snapshot) -/

namespace PureCerts633
open PureTangleKempe FastTangleData633

set_option maxRecDepth 2000000
set_option maxHeartbeats 0

theorem cert_225 : checkPureCCert cf_225 eqR_225 eqI_225 lbl_225 = true := by
  decide +kernel

theorem cert_292 : checkPureCCert cf_292 eqR_292 eqI_292 lbl_292 = true := by
  decide +kernel

theorem cert_293 : checkPureCCert cf_293 eqR_293 eqI_293 lbl_293 = true := by
  decide +kernel

theorem cert_313 : checkPureDCert cf_313 = true := by
  decide +kernel

theorem cert_487 : checkPureCCert cf_487 eqR_487 eqI_487 lbl_487 = true := by
  decide +kernel

end PureCerts633
