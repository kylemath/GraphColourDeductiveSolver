import PureTangleKempe
import FastTangleData633

/-! # PureCerts23 (12 configs, unified `SingleRuleK3.K3Prog` + Kempe, zero-snapshot) -/

namespace PureCerts633
open PureTangleKempe FastTangleData633

set_option maxRecDepth 2000000
set_option maxHeartbeats 0

theorem cert_101 : checkPureCCert dprog_101 cprog_101 cf_101 eqR_101 eqI_101 lbl_101 = true := by
  decide +kernel

theorem cert_162 : checkPureCCert dprog_162 cprog_162 cf_162 eqR_162 eqI_162 lbl_162 = true := by
  decide +kernel

theorem cert_164 : checkPureCCert dprog_164 cprog_164 cf_164 eqR_164 eqI_164 lbl_164 = true := by
  decide +kernel

theorem cert_191 : checkPureCCert dprog_191 cprog_191 cf_191 eqR_191 eqI_191 lbl_191 = true := by
  decide +kernel

theorem cert_195 : checkPureCCert dprog_195 cprog_195 cf_195 eqR_195 eqI_195 lbl_195 = true := by
  decide +kernel

theorem cert_203 : checkPureCCert dprog_203 cprog_203 cf_203 eqR_203 eqI_203 lbl_203 = true := by
  decide +kernel

theorem cert_256 : checkPureCCert dprog_256 cprog_256 cf_256 eqR_256 eqI_256 lbl_256 = true := by
  decide +kernel

theorem cert_275 : checkPureDCert dprog_275 cf_275 = true := by
  decide +kernel

theorem cert_384 : checkPureCCert dprog_384 cprog_384 cf_384 eqR_384 eqI_384 lbl_384 = true := by
  decide +kernel

theorem cert_447 : checkPureCCert dprog_447 cprog_447 cf_447 eqR_447 eqI_447 lbl_447 = true := by
  decide +kernel

theorem cert_470 : checkPureCCert dprog_470 cprog_470 cf_470 eqR_470 eqI_470 lbl_470 = true := by
  decide +kernel

theorem cert_537 : checkPureCCert dprog_537 cprog_537 cf_537 eqR_537 eqI_537 lbl_537 = true := by
  decide +kernel

end PureCerts633
