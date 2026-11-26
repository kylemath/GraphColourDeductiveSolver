import PureTangleKempe
import FastTangleData633

/-! # PureCerts25 (12 configs, unified `SingleRuleK3.K3Prog` + Kempe, zero-snapshot) -/

namespace PureCerts633
open PureTangleKempe FastTangleData633

set_option maxRecDepth 2000000
set_option maxHeartbeats 0

theorem cert_159 : checkPureCCert dprog_159 cprog_159 cf_159 eqR_159 eqI_159 lbl_159 = true := by
  decide +kernel

theorem cert_207 : checkPureDCert dprog_207 cf_207 = true := by
  decide +kernel

theorem cert_396 : checkPureCCert dprog_396 cprog_396 cf_396 eqR_396 eqI_396 lbl_396 = true := by
  decide +kernel

theorem cert_438 : checkPureDCert dprog_438 cf_438 = true := by
  decide +kernel

theorem cert_463 : checkPureCCert dprog_463 cprog_463 cf_463 eqR_463 eqI_463 lbl_463 = true := by
  decide +kernel

theorem cert_468 : checkPureCCert dprog_468 cprog_468 cf_468 eqR_468 eqI_468 lbl_468 = true := by
  decide +kernel

theorem cert_475 : checkPureCCert dprog_475 cprog_475 cf_475 eqR_475 eqI_475 lbl_475 = true := by
  decide +kernel

theorem cert_482 : checkPureDCert dprog_482 cf_482 = true := by
  decide +kernel

theorem cert_521 : checkPureCCert dprog_521 cprog_521 cf_521 eqR_521 eqI_521 lbl_521 = true := by
  decide +kernel

theorem cert_584 : checkPureCCert dprog_584 cprog_584 cf_584 eqR_584 eqI_584 lbl_584 = true := by
  decide +kernel

theorem cert_626 : checkPureCCert dprog_626 cprog_626 cf_626 eqR_626 eqI_626 lbl_626 = true := by
  decide +kernel

theorem cert_627 : checkPureDCert dprog_627 cf_627 = true := by
  decide +kernel

end PureCerts633
