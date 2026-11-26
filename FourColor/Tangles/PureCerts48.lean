import PureTangleKempe
import FastTangleData633

/-! # PureCerts48 (5 configs, unified `SingleRuleK3.K3Prog` + Kempe, zero-snapshot) -/

namespace PureCerts633
open PureTangleKempe FastTangleData633

set_option maxRecDepth 2000000
set_option maxHeartbeats 0

theorem cert_214 : checkPureDCert cf_214 = true := by
  decide +kernel

theorem cert_289 : checkPureCCert cf_289 eqR_289 eqI_289 lbl_289 = true := by
  decide +kernel

theorem cert_322 : checkPureCCert cf_322 eqR_322 eqI_322 lbl_322 = true := by
  decide +kernel

theorem cert_498 : checkPureCCert cf_498 eqR_498 eqI_498 lbl_498 = true := by
  decide +kernel

theorem cert_543 : checkPureCCert cf_543 eqR_543 eqI_543 lbl_543 = true := by
  decide +kernel

end PureCerts633
