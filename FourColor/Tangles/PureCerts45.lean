import PureTangleKempe
import FastTangleData633

/-! # PureCerts45 (5 configs, unified `SingleRuleK3.K3Prog` + Kempe, zero-snapshot) -/

namespace PureCerts633
open PureTangleKempe FastTangleData633

set_option maxRecDepth 2000000
set_option maxHeartbeats 0

theorem cert_220 : checkPureCCert dprog_220 cprog_220 cf_220 eqR_220 eqI_220 lbl_220 = true := by
  decide +kernel

theorem cert_226 : checkPureCCert dprog_226 cprog_226 cf_226 eqR_226 eqI_226 lbl_226 = true := by
  decide +kernel

theorem cert_295 : checkPureCCert dprog_295 cprog_295 cf_295 eqR_295 eqI_295 lbl_295 = true := by
  decide +kernel

theorem cert_509 : checkPureCCert dprog_509 cprog_509 cf_509 eqR_509 eqI_509 lbl_509 = true := by
  decide +kernel

theorem cert_546 : checkPureCCert dprog_546 cprog_546 cf_546 eqR_546 eqI_546 lbl_546 = true := by
  decide +kernel

end PureCerts633
