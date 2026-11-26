import PureTangleKempe
import FastTangleData633

/-! # PureCerts42 (5 configs, unified `SingleRuleK3.K3Prog` + Kempe, zero-snapshot) -/

namespace PureCerts633
open PureTangleKempe FastTangleData633

set_option maxRecDepth 2000000
set_option maxHeartbeats 0

theorem cert_294 : checkPureCCert dprog_294 cprog_294 cf_294 eqR_294 eqI_294 lbl_294 = true := by
  decide +kernel

theorem cert_303 : checkPureCCert dprog_303 cprog_303 cf_303 eqR_303 eqI_303 lbl_303 = true := by
  decide +kernel

theorem cert_305 : checkPureDCert dprog_305 cf_305 = true := by
  decide +kernel

theorem cert_488 : checkPureCCert dprog_488 cprog_488 cf_488 eqR_488 eqI_488 lbl_488 = true := by
  decide +kernel

theorem cert_535 : checkPureCCert dprog_535 cprog_535 cf_535 eqR_535 eqI_535 lbl_535 = true := by
  decide +kernel

end PureCerts633
