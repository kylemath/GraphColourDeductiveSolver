import PureTangleKempe
import FastTangleData633

/-! # PureCerts54 (5 configs, unified `SingleRuleK3.K3Prog` + Kempe, zero-snapshot) -/

namespace PureCerts633
open PureTangleKempe FastTangleData633

set_option maxRecDepth 2000000
set_option maxHeartbeats 0

theorem cert_233 : checkPureCCert dprog_233 cprog_233 cf_233 eqR_233 eqI_233 lbl_233 = true := by
  decide +kernel

theorem cert_298 : checkPureCCert dprog_298 cprog_298 cf_298 eqR_298 eqI_298 lbl_298 = true := by
  decide +kernel

theorem cert_321 : checkPureCCert dprog_321 cprog_321 cf_321 eqR_321 eqI_321 lbl_321 = true := by
  decide +kernel

theorem cert_400 : checkPureDCert dprog_400 cf_400 = true := by
  decide +kernel

theorem cert_534 : checkPureCCert dprog_534 cprog_534 cf_534 eqR_534 eqI_534 lbl_534 = true := by
  decide +kernel

end PureCerts633
