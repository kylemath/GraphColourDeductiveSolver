import PureTangleKempe
import FastTangleData633

/-! # PureCerts39 (5 configs, unified `SingleRuleK3.K3Prog` + Kempe, zero-snapshot) -/

namespace PureCerts633
open PureTangleKempe FastTangleData633

set_option maxRecDepth 2000000
set_option maxHeartbeats 0

theorem cert_212 : checkPureCCert cf_212 eqR_212 eqI_212 lbl_212 = true := by
  decide +kernel

theorem cert_276 : checkPureCCert cf_276 eqR_276 eqI_276 lbl_276 = true := by
  decide +kernel

theorem cert_317 : checkPureCCert cf_317 eqR_317 eqI_317 lbl_317 = true := by
  decide +kernel

theorem cert_319 : checkPureCCert cf_319 eqR_319 eqI_319 lbl_319 = true := by
  decide +kernel

theorem cert_397 : checkPureDCert cf_397 = true := by
  decide +kernel

end PureCerts633
