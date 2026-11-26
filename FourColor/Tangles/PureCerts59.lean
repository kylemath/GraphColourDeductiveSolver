import PureTangleKempe
import FastTangleData633

/-! # PureCerts59 (5 configs, unified `SingleRuleK3.K3Prog` + Kempe, zero-snapshot) -/

namespace PureCerts633
open PureTangleKempe FastTangleData633

set_option maxRecDepth 2000000
set_option maxHeartbeats 0

theorem cert_282 : checkPureCCert dprog_282 cprog_282 cf_282 eqR_282 eqI_282 lbl_282 = true := by
  decide +kernel

theorem cert_311 : checkPureCCert dprog_311 cprog_311 cf_311 eqR_311 eqI_311 lbl_311 = true := by
  decide +kernel

theorem cert_398 : checkPureCCert dprog_398 cprog_398 cf_398 eqR_398 eqI_398 lbl_398 = true := by
  decide +kernel

theorem cert_506 : checkPureCCert dprog_506 cprog_506 cf_506 eqR_506 eqI_506 lbl_506 = true := by
  decide +kernel

theorem cert_563 : checkPureCCert dprog_563 cprog_563 cf_563 eqR_563 eqI_563 lbl_563 = true := by
  decide +kernel

end PureCerts633
