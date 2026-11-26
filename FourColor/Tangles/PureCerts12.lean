import PureTangleKempe
import FastTangleData633

/-! # PureCerts12 (17 configs, unified `SingleRuleK3.K3Prog` + Kempe, zero-snapshot) -/

namespace PureCerts633
open PureTangleKempe FastTangleData633

set_option maxRecDepth 2000000
set_option maxHeartbeats 0

theorem cert_7 : checkPureDCert dprog_7 cf_7 = true := by
  decide +kernel

theorem cert_8 : checkPureDCert dprog_8 cf_8 = true := by
  decide +kernel

theorem cert_14 : checkPureCCert dprog_14 cprog_14 cf_14 eqR_14 eqI_14 lbl_14 = true := by
  decide +kernel

theorem cert_35 : checkPureCCert dprog_35 cprog_35 cf_35 eqR_35 eqI_35 lbl_35 = true := by
  decide +kernel

theorem cert_42 : checkPureCCert dprog_42 cprog_42 cf_42 eqR_42 eqI_42 lbl_42 = true := by
  decide +kernel

theorem cert_46 : checkPureCCert dprog_46 cprog_46 cf_46 eqR_46 eqI_46 lbl_46 = true := by
  decide +kernel

theorem cert_57 : checkPureCCert dprog_57 cprog_57 cf_57 eqR_57 eqI_57 lbl_57 = true := by
  decide +kernel

theorem cert_132 : checkPureDCert dprog_132 cf_132 = true := by
  decide +kernel

theorem cert_241 : checkPureCCert dprog_241 cprog_241 cf_241 eqR_241 eqI_241 lbl_241 = true := by
  decide +kernel

theorem cert_361 : checkPureCCert dprog_361 cprog_361 cf_361 eqR_361 eqI_361 lbl_361 = true := by
  decide +kernel

theorem cert_441 : checkPureCCert dprog_441 cprog_441 cf_441 eqR_441 eqI_441 lbl_441 = true := by
  decide +kernel

theorem cert_464 : checkPureCCert dprog_464 cprog_464 cf_464 eqR_464 eqI_464 lbl_464 = true := by
  decide +kernel

theorem cert_481 : checkPureDCert dprog_481 cf_481 = true := by
  decide +kernel

theorem cert_556 : checkPureCCert dprog_556 cprog_556 cf_556 eqR_556 eqI_556 lbl_556 = true := by
  decide +kernel

theorem cert_575 : checkPureCCert dprog_575 cprog_575 cf_575 eqR_575 eqI_575 lbl_575 = true := by
  decide +kernel

theorem cert_576 : checkPureDCert dprog_576 cf_576 = true := by
  decide +kernel

theorem cert_597 : checkPureDCert dprog_597 cf_597 = true := by
  decide +kernel

end PureCerts633
