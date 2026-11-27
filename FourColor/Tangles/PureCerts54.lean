import PureTangleKempe
import FastTangleData633

/-! # PureCerts54 (5 configs, unified `SingleRuleK3.K3Prog` + Kempe, zero-snapshot) -/

namespace PureCerts633
open PureTangleKempe FastTangleData633

set_option maxRecDepth 2000000
set_option maxHeartbeats 0

theorem cert_233 : checkPureCCert cf_233 eqR_233 eqI_233 lbl_233 = true := by
  decide +kernel

theorem cert_298 : checkPureCCert cf_298 eqR_298 eqI_298 lbl_298 = true := by
  decide +kernel

theorem cert_321 : checkPureCCert cf_321 eqR_321 eqI_321 lbl_321 = true := by
  decide +kernel

theorem cert_400 : checkPureDCert cf_400 = true := by
  decide +kernel

theorem cert_534 : checkPureCCert cf_534 eqR_534 eqI_534 lbl_534 = true := by
  decide +kernel

end PureCerts633
