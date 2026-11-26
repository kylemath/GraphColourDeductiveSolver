import PureTangleKempe
import FastTangleData633

/-! # PureCerts55 (5 configs, unified `SingleRuleK3.K3Prog` + Kempe, zero-snapshot) -/

namespace PureCerts633
open PureTangleKempe FastTangleData633

set_option maxRecDepth 2000000
set_option maxHeartbeats 0

theorem cert_269 : checkPureCCert dprog_269 cprog_269 cf_269 eqR_269 eqI_269 lbl_269 = true := by
  decide +kernel

theorem cert_318 : checkPureCCert dprog_318 cprog_318 cf_318 eqR_318 eqI_318 lbl_318 = true := by
  decide +kernel

theorem cert_489 : checkPureCCert dprog_489 cprog_489 cf_489 eqR_489 eqI_489 lbl_489 = true := by
  decide +kernel

theorem cert_552 : checkPureDCert dprog_552 cf_552 = true := by
  decide +kernel

theorem cert_562 : checkPureCCert dprog_562 cprog_562 cf_562 eqR_562 eqI_562 lbl_562 = true := by
  decide +kernel

end PureCerts633
